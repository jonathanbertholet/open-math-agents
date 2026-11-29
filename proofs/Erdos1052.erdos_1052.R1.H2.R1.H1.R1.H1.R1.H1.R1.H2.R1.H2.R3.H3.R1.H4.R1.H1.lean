import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1

-- Credit: @jonathanbertholet

/-!
Kernel-checked replay for the exponent-seven branch with 13 present.
The general finite-horizon and prime-path proofs are adapted from
kaleidoKurt's exponent-eleven census at 9d57dd882091edf13528cb0b5bff339c2d6fda8f.
That work credits MatriX-'s candidate enumeration and studer's prime-path
inequality. The residue-specific reduction is CelestiaDominance's PR #50969.
The larger window calculation in parent desk note #264539 is by 7fff-zip.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
/-- Jump directly to a power of two that can enter the window. -/
def lowerShift (lo z : Nat) : Nat :=
  let q := lo / z
  if q=0 then 0 else q.log2+1

theorem lowerShift_le {lo z r : Nat} (hz : 0<z) (hr : lo < z*2^r) :
    lowerShift lo z ≤ r := by
  have hq : lo/z < 2^r :=
    (Nat.div_lt_iff_lt_mul hz).mpr (by simpa only [Nat.mul_comm] using hr)
  change (if lo/z = 0 then 0 else (lo/z).log2+1) ≤ r
  split
  · omega
  · rename_i h
    exact Nat.succ_le_of_lt ((Nat.log2_lt h).mpr hq)

def shifts (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      let z := 2*(3^j*d)
      doubles (hi+1) K (z*2^lowerShift lo z)

def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b lo hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))

theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  let z := 2*(3^j*d)
  have dz : d ≠ 0 := by
    intro hz
    change p+1 = 2^k*3^j*d at hform
    simp [hz] at hform
  have hz : 0<z := by dsimp [z]; positivity
  have hshift : p+1 = z*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = (2*(3^j*d))*2^r
    ac_rfl
  let t := lowerShift lo z
  have ht : t≤r := lowerShift_le hz (by omega)
  have hsum : t+(r-t)=r := by omega
  have hspec : p+1 = (z*2^t)*2^(r-t) := by
    rw [mul_assoc,← pow_add,hsum]
    exact hshift
  have hm : p+1 ∈ shifts K b lo hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    change p+1 ∈ doubles (hi+1) K (z*2^t)
    rw [hspec]
    exact doubles_complete _ _ _ _ (by omega) (by rw [←hspec]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r^2*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r^2*a^(e%2))%m ≡ a^e [MOD m]
      rw [pow_two]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^64

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

end OMA.ElevenCensusReplay

/-! Strong compositeness witnesses for candidates in the finite windows. -/
namespace OMA.SevenPrime

open ElevenCensusReplay

private theorem val_of_one {p x : ℕ} (pr : p.Prime) (hx : x<p) (h : (x : ZMod p)=1) :
    x=1 := by
  letI : Fact (1<p) := ⟨pr.one_lt⟩
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, ZMod.val_one p] using
    congrArg ZMod.val h

private theorem val_of_neg_one {p x : ℕ} (pr : p.Prime) (hx : x<p)
    (h : (x : ZMod p) = -1) : x=p-1 := by
  have hc : ((p-1 : ℕ) : ZMod p) = -1 := by
    have hsum : (((p-1)+1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel pr.one_lt.le]
      exact ZMod.natCast_self p
    push_cast at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have h' : (x : ZMod p) = ((p-1 : ℕ) : ZMod p) := h.trans hc.symm
  exact (Nat.mod_eq_of_lt hx).symm.trans
    (((ZMod.natCast_eq_natCast_iff' _ _ _).mp h').trans (Nat.mod_eq_of_lt (by omega)))

def squarePass (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => (x == p-1) || squarePass p k (x^2%p)

/-- A 2-power root of unity is 1 or reaches -1 before the last squaring. -/
private theorem square_chain {p : ℕ} (pr : p.Prime) (k x : ℕ) (hx : x<p)
    (h : (x : ZMod p)^(2^k)=1) : x=1 ∨ squarePass p k x=true := by
  letI : Fact p.Prime := ⟨pr⟩
  induction k generalizing x with
  | zero =>
    left
    exact val_of_one pr hx (by simpa using h)
  | succ k ih =>
    let y := x^2%p
    have hy : y<p := Nat.mod_lt _ pr.pos
    have ycast : (y : ZMod p)=(x : ZMod p)*(x : ZMod p) := by
      simp [y,ZMod.natCast_mod,Nat.cast_pow,pow_two]
    have hyPow : (y : ZMod p)^(2^k)=1 := by
      rw [ycast,←pow_two,←pow_mul]
      simpa only [pow_succ,Nat.mul_comm (2^k) 2] using h
    rcases ih y hy hyPow with vone | vminus
    · have hsq : (x : ZMod p)*(x : ZMod p)=1 := by
        rw [←ycast,vone,Nat.cast_one]
      rcases mul_self_eq_one_iff.mp hsq with he | he
      · exact Or.inl (val_of_one pr hx he)
      · exact Or.inr (by simp [squarePass,val_of_neg_one pr hx he])
    · exact Or.inr (by simp [squarePass,show squarePass p k (x^2%p)=true from vminus])

def strongReject (p a : ℕ) : Bool :=
  decide (1<a ∧ a<p ∧ p+1<2^128) &&
    let s := valuation 2 128 (p-1)
    let d := (p-1)/2^s
    let x := Core243Event.modPow p a 128 d
    !((x==1) || squarePass p s x)

theorem strongReject_sound {p a : ℕ} (h : strongReject p a = true) : ¬p.Prime := by
  intro pr
  unfold strongReject at h
  obtain ⟨facts, failed⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨above,below,limit⟩ := of_decide_eq_true facts
  have p1 : 0<p-1 := by have := pr.one_lt; omega
  let s := valuation 2 128 (p-1)
  let d := (p-1)/2^s
  let x := Core243Event.modPow p a 128 d
  have vs : s=(p-1).factorization 2 :=
    valuation_correct Nat.prime_two 128 (p-1) p1 (by omega)
  have dv : 2^s∣p-1 := by
    rw [vs]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization p1.ne').mpr le_rfl
  have factor : d*2^s=p-1 := Nat.div_mul_cancel dv
  have dl : d<2^128 := (Nat.div_le_self (p-1) _).trans_lt (by omega)
  have xlt : x<p := Core243Event.modPow_lt p a 128 d pr.pos
  have xmod : (x : ZMod p)=(a : ZMod p)^d := by
    rw [show x=a^d%p from Core243Event.modPow_correct p a 128 d pr.pos dl,
      ZMod.natCast_mod,Nat.cast_pow]
  have hn : ¬p∣a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have cp : a.Coprime p := ((pr.coprime_iff_not_dvd).mpr hn).symm
  have f := (ZMod.natCast_eq_natCast_iff (a^(p-1)) 1 p).mpr
    (Nat.ModEq.pow_card_sub_one_eq_one pr cp)
  have hpow : (x : ZMod p)^(2^s)=1 := by
    rw [xmod,←pow_mul,factor]
    simpa only [Nat.cast_pow,Nat.cast_one] using f
  have passed : ((x==1) || squarePass p s x)=true := by
    rcases square_chain pr s x xlt hpow with h1 | hs
    · simp [h1]
    · simp [hs]
  change (!((x==1) || squarePass p s x))=true at failed
  simp [passed] at failed


private def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private def trialProduct : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

private theorem primeCoprimeProd {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (h : ∀ q∈ps, 0<q ∧ q<p) : p.Coprime ps.prod := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨q0,qp⟩ := h q (by simp)
    have nd : ¬p∣q := fun dq => (not_le_of_gt qp) (Nat.le_of_dvd q0 dq)
    exact ((hp.coprime_iff_not_dvd).mpr nd).mul_right (ih fun x hx => h x (by simp [hx]))

/-- One gcd with the fixed product replaces repeated small-divisor tests
for candidates larger than every factor in that product. -/
def gcdReject (p : ℕ) : Bool :=
  if p≤251 then Core243Event.trialReject p else p.gcd trialProduct != 1

theorem gcdReject_sound {p : ℕ} (h : gcdReject p = true) : ¬p.Prime := by
  unfold gcdReject at h
  split at h
  · exact Core243Event.trialReject_sound h
  · rename_i hlarge
    intro hp
    have shape : trialPrimes.prod = trialProduct := by decide +kernel
    have bounds : trialPrimes.all (fun q => decide (0<q ∧ q≤251)) = true := by decide
    have hcop := primeCoprimeProd hp trialPrimes (by
      intro q hq
      obtain ⟨h0,h1⟩ := of_decide_eq_true (List.all_eq_true.mp bounds q hq)
      exact ⟨h0,h1.trans_lt (Nat.lt_of_not_ge hlarge)⟩)
    have g : p.gcd trialProduct = 1 := by simpa only [Nat.Coprime,shape] using hcop
    simp [g] at h

def reject (p : ℕ) : Bool :=
  gcdReject p || (decide (63001 < p) && (strongReject p 2 || strongReject p 3))

theorem reject_sound {p : ℕ} (h : reject p = true) : ¬p.Prime := by
  simp only [reject,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with hg | ⟨_,h2|h3⟩
  · exact gcdReject_sound hg
  · exact strongReject_sound h2
  · exact strongReject_sound h3

end OMA.SevenPrime

namespace OMA.ElevenCensusReplay

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (_present : Bool) : List ℕ := [5,7,11,13,23,43,137,257,547]

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool := SevenPrime.reject p

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime :=
  SevenPrime.reject_sound h

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (_present : Bool) (parts : List ℕ) : Node :=
  ⟨[5,13],parts,150345,18,17⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge
namespace OMA.ElevenPartitionBridge
open Finset

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 64≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 64≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 64≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 64≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 64≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 64≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 64≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/-! A certified suffix cut for a sorted finite prime catalog. -/
namespace OMA.SevenSuffix

open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
open ElevenReplaySound ElevenReplayCap

/-- Test one suffix at a time. Verification uses the final cut directly. -/
def excludesSuffix (s : Node) : List ℕ → Bool
  | [] => true
  | q::qs =>
    let v := cap (q::qs) s q (ceiling s)
    decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

def chooseCut (s : Node) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if excludesSuffix s (ps.drop mid) then chooseCut s ps fuel lo mid
      else chooseCut s ps fuel (mid+1) hi
    else lo

def suggestedCut (s : Node) (ps : List ℕ) : ℕ :=
  if excludesSuffix s ps then 0 else
  if excludesSuffix s (ps.drop 1) then 1 else
  if excludesSuffix s (ps.drop 2) then 2 else
    chooseCut s ps (ps.length.log2+2) 3 ps.length

def trim (s : Node) (ps : List ℕ) : List ℕ :=
  let cut := suggestedCut s ps
  if excludesSuffix s (ps.drop cut) then ps.take cut else ps

private theorem mem_drop_of_not_take {ps : List ℕ} {k p : ℕ}
    (hp : p ∈ ps) (hout : p ∉ ps.take k) : p ∈ ps.drop k := by
  have hm : p ∈ ps.take k ++ ps.drop k := by simpa only [List.take_append_drop] using hp
  exact (List.mem_append.mp hm).resolve_left hout

private theorem suffix_catalog {s : Node} {S : Finset ℕ} {ps : List ℕ} {k p : ℕ}
    (catalog : Cata s.openPrimes.toFinset S (ps.map (tag s)) (ceiling s))
    (hp : p ∈ ps) (hout : p ∉ ps.take k) (least : ∀q∈S,p≤q) :
    Cata s.openPrimes.toFinset S ((ps.drop k).map (tag s)) (ceiling s) := by
  have order := catalog.order
  unfold ElevenRemainingWeight.ordered at order
  rw [List.pairwise_map] at order
  have joined : (ps.take k ++ ps.drop k).Pairwise (· ≤ ·) :=
    (List.take_append_drop k ps).symm ▸ order
  obtain ⟨_, tail, between⟩ := List.pairwise_append.mp joined
  have pTail := mem_drop_of_not_take hp hout
  constructor
  · exact List.pairwise_map.mpr tail
  · intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact catalog.bounds _ (List.mem_map_of_mem (List.mem_of_mem_drop hq))
  · intro q hq hi old
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp (catalog.cover q hq hi old)
    have xq : x=q := congrArg ElevenRemainingWeight.Entry.p eq
    subst x
    apply List.mem_map.mpr
    refine ⟨q,mem_drop_of_not_take hx ?_,eq⟩
    intro hqhead
    have qp : q≤p := between _ hqhead _ pTail
    exact hout ((Nat.le_antisymm qp (least _ hq)) ▸ hqhead)

private theorem suffix_not_excluded {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ}
    {p k : ℕ} (r : Realizes present a s S) (ha : 64≤a)
    (lim : ceiling s+1<2^128)
    (pc : p∈choices present s (floor s) (ceiling s))
    (hp : p∈S) (least : ∀q∈S,p≤q)
    (hout : p∉(choices present s (floor s) (ceiling s)).take k) :
    excludesSuffix s ((choices present s (floor s) (ceiling s)).drop k) ≠ true := by
  let ps := choices present s (floor s) (ceiling s)
  obtain ⟨plow,phigh⟩ := choice_bounds pc
  have low (q : ℕ) (hq : q∈S) : floor s≤q := plow.trans (least q hq)
  have catalog : Cata s.openPrimes.toFinset S (ps.map (tag s)) (ceiling s) :=
    choices_catalog r.state r.nodup (r.first_two.trans (le_max_left _ _)) low lim
      (fun q hq raw short => choice_mem r hq raw short)
  have cutCat := suffix_catalog catalog pc hout least
  have pTail := mem_drop_of_not_take pc hout
  intro forbidden
  change excludesSuffix s (ps.drop k) = true at forbidden
  cases shape : ps.drop k with
  | nil => simp [ps,shape] at pTail
  | cons t rest =>
    rw [shape] at cutCat forbidden
    let v := cap (t::rest) s t (ceiling s)
    have major : (∏q∈S,AW q) ≤ (v.numerator:ℚ)/v.denominator :=
      cap_sound r.state cutCat r.nodup rfl
        (fun j hj => r.counts j (mem_Icc.mp hj).1)
        (bounded_cost (r.state.total.le.trans r.small))
        ⟨p,hp,phigh⟩
    have capQ : (v.denominator:ℚ)*(∏q∈S,AW q) ≤ v.numerator := by
      by_cases hz : v.denominator=0
      · simp [hz]
      · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero hz
        simpa only [mul_comm] using (le_div_iff₀ pos).mp major
    let N : ℚ := ((2^s.twos:ℕ):ℚ)
    let W : ℚ := ∏p∈S,AW p
    have lowQ : 2*(s.denominator:ℚ)*threshold ≤ N*W*((threshold:ℚ)+1) :=
      (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have N0 : 0 ≤ N*((threshold:ℚ)+1) := by dsimp [N]; positivity
    have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
      _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
      _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
        mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
      _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
      _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
      _ = _ := by ring
    have allowed : s.denominator*v.denominator*(2*threshold) ≤ 2^s.twos*v.numerator*(threshold+1) := by
      dsimp only [N] at rat
      exact_mod_cast rat
    exact (Nat.not_lt_of_ge allowed) (of_decide_eq_true forbidden)

theorem trim_complete {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ}
    {p : ℕ} (r : Realizes present a s S) (ha : 64≤a) (lim : ceiling s+1<2^128)
    (pc : p∈choices present s (floor s) (ceiling s))
    (hp : p∈S) (least : ∀q∈S,p≤q) :
    p∈trim s (choices present s (floor s) (ceiling s)) := by
  unfold trim
  dsimp only
  split
  · rename_i excludedSuffix
    by_contra hout
    exact suffix_not_excluded r ha lim pc hp least hout excludedSuffix
  · exact pc

def children (present : Bool) (s : Node) : Option (List Node) :=
  let n := 2^s.twos
  if 2*s.denominator≤n then some [] else
  if threshold*(2*s.denominator-n)≤n then none else
  let hi := ceiling s
  if hi+1≥2^128 then none else
  let ps := choices present s (floor s) hi
  some ((trim s ps).map (after s))

theorem children_complete {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ}
    {xs : List Node} (r : Realizes present a s S) (ha : 64≤a)
    (h : children present s = some xs) :
    ∃ p∈S, after s p∈xs ∧ Realizes present a (after s p) (S.erase p) := by
  have upper := below_two r ha
  unfold children at h
  simp only [if_neg (not_le_of_gt upper)] at h
  split at h
  · contradiction
  · rename_i gap
    split at h
    · contradiction
    · rename_i large
      have limit : ceiling s+1<2^128 := Nat.lt_of_not_ge large
      obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper (Nat.lt_of_not_ge gap) limit
      have preserved := trim_complete r ha limit pc hp least
      have eq := Option.some.inj h
      exact ⟨p,hp,eq ▸ List.mem_map_of_mem preserved,after_realizes r hp least short⟩

def replay (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s => ((children present s).map (fun xs => xs.all (replay present fuel))).getD false

theorem replay_sound {present : Bool} {a : ℕ} (ha : 64≤a) :
    ∀ fuel s S, replay present fuel s = true → ¬Realizes present a s S := by
  intro fuel
  induction fuel with
  | zero => intro s S h; simp [replay] at h
  | succ fuel ih =>
    intro s S h r
    cases cs : children present s with
    | none => simp [replay,cs] at h
    | some xs =>
      have all : xs.all (replay present fuel) = true := by simpa only [replay,cs,Option.map_some,Option.getD_some] using h
      obtain ⟨p,hp,hn,hr⟩ := children_complete r ha cs
      exact ih _ _ (List.all_eq_true.mp all _ hn) hr

end OMA.SevenSuffix

/-! Join independently checked portions of the finite replay. -/
namespace OMA.SevenCuts

open ElevenCensusReplay SevenSuffix

deriving instance DecidableEq for Node

/-- Check the inexpensive keys before comparing the complete state. -/
def sameBoundary (ref : ℕ × Node) (fuel : ℕ) (s : Node) : Bool :=
  (ref.1==fuel) && (ref.2.first==s.first) && decide (ref.2=s)

private theorem matched_known {refs : List (ℕ × Node)} {fuel : ℕ} {s : Node}
    (known : ∀ r ∈ refs, replay true r.1 r.2 = true)
    (h : refs.any (fun r => sameBoundary r fuel s) = true) :
    replay true fuel s = true := by
  obtain ⟨r,hr,hit⟩ := List.any_eq_true.mp h
  simp only [sameBoundary,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  simpa only [hit.1.1,hit.2] using known r hr

def cutRun (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.any (fun r => sameBoundary r 0 s)
  | fuel+1, s =>
    if refs.any (fun r => sameBoundary r (fuel+1) s) then true
    else
      match children true s with
      | none => false
      | some xs => xs.all (cutRun refs fuel)

theorem cut_sound {refs : List (ℕ × Node)} (known : ∀ r ∈ refs, replay true r.1 r.2 = true) :
    ∀ fuel s, cutRun refs fuel s = true → replay true fuel s = true := by
  intro fuel
  induction fuel with
  | zero => intro s h; exact matched_known known h
  | succ fuel ih =>
    intro s h
    cases matchRef : refs.any (fun r => sameBoundary r (fuel+1) s) with
    | true => exact matched_known known matchRef
    | false =>
      cases next : children true s with
      | none => simp [cutRun,matchRef,next] at h
      | some xs =>
        have checked : xs.all (cutRun refs fuel) = true := by simpa [cutRun,matchRef,next] using h
        simp only [replay,next,Option.map_some,Option.getD_some]
        exact List.all_eq_true.mpr fun t ht => ih t (List.all_eq_true.mp checked t ht)

end OMA.SevenCuts

namespace OMA.SevenCuts

open ElevenCensusReplay SevenSuffix

/-- Store each verified state once so its parent can link to it directly. -/
structure Checked where
  state : ℕ × Node
  verified : replay true state.1 state.2 = true

def direct (state : ℕ × Node) (checked : replay true state.1 state.2 = true) : Checked :=
  ⟨state, checked⟩

def fromCuts (state : ℕ × Node) (refs : List Checked)
    (checked : cutRun (refs.map Checked.state) state.1 state.2 = true) : Checked :=
  ⟨state, cut_sound (fun _ h => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact r.verified) _ _ checked⟩

end OMA.SevenCuts

/-! Cancel the forced support and identify the two possible remaining budgets. -/
namespace OMA.SevenThirteen

open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private def forced : Finset ℕ := {5,7,11,13,23,43,137,257,547}

private theorem cancel_forced {a : ℕ} {P : Finset ℕ} (hF : forced ⊆ P)
    (h : (2^a+1)*2188*(∏ p ∈ P,(p+1)) = 2^(a+1)*2187*(∏ p ∈ P,p)) :
    (2^a+1)*2^18*(∏ p ∈ P \ forced,(p+1)) =
      2^(a+1)*150345*(∏ p ∈ P \ forced,p) := by
  classical
  have plus := Finset.prod_sdiff (f := fun p : ℕ => p+1) hF
  have plain := Finset.prod_sdiff (f := fun p : ℕ => p) hF
  rw [←plus, ←plain] at h
  have left : 2188 * (∏ p ∈ forced, (p+1)) = 1386759609081 * 2^18 := by
    decide +kernel
  have right : 2187 * (∏ p ∈ forced, p) = 1386759609081 * 150345 := by
    decide +kernel
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1386759609081)
  calc
    _ = (2^a+1)*(1386759609081*2^18)*(∏ p ∈ P \ forced,(p+1)) := by ring
    _ = (2^a+1)*2188*((∏ p ∈ P \ forced,(p+1))*∏ p ∈ forced,(p+1)) := by
      rw [←left]
      ring
    _ = 2^(a+1)*2187*((∏ p ∈ P \ forced,p)*∏ p ∈ forced,p) := h
    _ = 2^(a+1)*(1386759609081*150345)*(∏ p ∈ P \ forced,p) := by
      rw [←right]
      ring
    _ = _ := by ring

private theorem no_ternary_source {a : ℕ} (ha : a % 16 = 8) : ¬ 3 ∣ 2^a+1 := by
  have he : a = 2 * (a / 2) := by omega
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hpow := h.pow (a / 2)
  have heq : (2 : ℕ)^a = 4^(a/2) := by
    conv_lhs => rw [he,pow_mul]
    rfl
  rw [heq]
  have hmod := hpow.add_right 1
  simp only [one_pow, Nat.ModEq] at hmod
  intro hd
  have hzero := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem two_valuation (e : ℕ) : ((2:ℕ)^e).factorization 3 = 0 := by
  rw [Nat.factorization_pow, Nat.prime_two.factorization]
  simp [Finsupp.single_apply]

private theorem remaining_cost {a : ℕ} {S : Finset ℕ} (ha : a % 16 = 8)
    (hP : ∀ p ∈ S, p.Prime ∧ p ≠ 3)
    (h : (2^a+1)*2^18*(∏ p ∈ S,(p+1)) = 2^(a+1)*150345*(∏ p ∈ S,p)) :
    ∑ p ∈ S,cost p = 2 := by
  have hpos : (∏ p ∈ S,p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hpplus : (∏ p ∈ S,(p+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => (by omega : p+1≠0))
  have hz : (∏ p ∈ S,p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨prime, h3⟩ := hP p hp
    simp [prime.factorization, Finsupp.single_apply, Ne.symm h3]
  have p257 : Nat.Prime 257 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have hc : (150345 : ℕ).factorization 3 = 2 := by
    rw [show (150345 : ℕ) = 3^2*257*5*13 by decide,
      Nat.factorization_mul (by decide : 3^2*257*5 ≠ 0) (by decide : 13 ≠ 0),
      Nat.factorization_mul (by decide : 3^2*257 ≠ 0) (by decide : 5 ≠ 0),
      Nat.factorization_mul (by decide : 3^2 ≠ 0) (by decide : 257 ≠ 0),
      Nat.factorization_pow, p257.factorization, p5.factorization,
      p13.factorization, Nat.prime_three.factorization]
    simp [Finsupp.add_apply,Finsupp.single_apply]
  have hfac := congrArg (fun n : ℕ => n.factorization 3) h
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^18≠0) hpplus,
    Nat.factorization_mul (by positivity : (2:ℕ)^a+1≠0) (by decide : (2:ℕ)^18≠0),
    Nat.factorization_mul (by positivity : (2:ℕ)^(a+1)*150345≠0) hpos,
    Nat.factorization_mul (by positivity : (2:ℕ)^(a+1)≠0) (by decide : (150345:ℕ)≠0),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (no_ternary_source ha), two_valuation, two_valuation,
    hc, hz, Nat.factorization_prod_apply (fun p _ => (by omega : p+1≠0))] at hfac
  simpa only [zero_add, add_zero] using hfac

private theorem count_zero_above_two {S : Finset ℕ} (hs : ∑ p ∈ S,cost p = 2)
    {j : ℕ} (hj : 2 < j) : count S j = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
  have hle := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hm
  omega

private theorem two_partition {S : Finset ℕ} (hs : ∑ p ∈ S,cost p = 2) :
    ∃ parts : List ℕ, (parts = [2] ∨ parts = [1,1]) ∧
      parts.sum = 2 ∧ 0 ∉ parts ∧ ∀ j, 0 < j → parts.count j = count S j := by
  have total := (partition_value S (bounded_cost (by omega))).trans hs
  simp only [partition, value, count_zero_above_two hs (by decide : 2 < 3),
    count_zero_above_two hs (by decide : 2 < 4), count_zero_above_two hs (by decide : 2 < 5),
    mul_zero, add_zero] at total
  by_cases ht : count S 2 = 0
  · have h1 : count S 1 = 2 := by omega
    refine ⟨[1,1], Or.inr rfl, by decide, by decide, ?_⟩
    intro j hj
    by_cases hlarge : 2 < j
    · simp [count_zero_above_two hs hlarge, show 1 ≠ j by omega]
    · interval_cases j <;> norm_num [List.count_cons, List.count_nil, h1, ht]
  · have h1 : count S 1 = 0 := by omega
    have h2 : count S 2 = 1 := by omega
    refine ⟨[2], Or.inl rfl, by decide, by decide, ?_⟩
    intro j hj
    by_cases hlarge : 2 < j
    · simp [count_zero_above_two hs hlarge, show 2 ≠ j by omega]
    · interval_cases j <;> norm_num [List.count_cons, List.count_nil, h1, h2]

theorem initial_state {a : ℕ} {P : Finset ℕ} (hres : a % 16 = 8)
    (primes : ∀ p ∈ P,p.Prime ∧ p≠2 ∧ p≠3)
    (sub : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (no257 : ∀ p ∈ P, ¬257∣p+1)
    (h : (2^a+1)*2188*(∏ p ∈ P,(p+1)) = 2^(a+1)*2187*(∏ p ∈ P,p))
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) :
    let S := P \ forced
    ∃ parts : List ℕ, (parts = [2] ∨ parts = [1,1]) ∧ Realizes true a (start true parts) S := by
  classical
  let S := P \ forced
  let O : Finset ℕ := [5,13].toFinset
  have hF : forced ⊆ P := by
    intro p hp
    simp only [forced, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | assumption | exact sub (by decide)
  have hS : S ⊆ P := sdiff_subset
  have balance := cancel_forced hF h
  have cost_total := remaining_cost hres (fun p hp => ⟨(primes p (hS hp)).1,(primes p (hS hp)).2.2⟩) balance
  obtain ⟨parts, hparts, hsum, hzero, hcounts⟩ := two_partition cost_total
  have hn : denominator 2 O = 150345 := by decide +kernel
  have hO : O = ({5,13} : Finset ℕ) := by decide
  have hsmall (p : ℕ) (hp : p ∈ S) : 17 ≤ p := by
    have pn := (primes p (hS hp)).1
    have n2 := (primes p (hS hp)).2.1
    have n3 := (primes p (hS hp)).2.2
    have hnf : p ∉ forced := (mem_sdiff.mp hp).2
    by_contra! hh
    interval_cases p <;> first | contradiction | (solve | norm_num at pn) |
      exact hnf (by decide)
  have state : State a 18 2 O S := by
    refine ⟨?_, ?_, ?_, fun p hp => no257 p (hS hp), cost_total, ?_⟩
    · intro p hp
      rw [hO] at hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    · intro p hp
      exact ⟨(primes p (hS hp)).1, (by decide : 5≤17).trans (hsmall p hp)⟩
    · apply disjoint_left.mpr
      intro p hp ho
      exact (mem_sdiff.mp ho).2 ((by decide : O ⊆ forced) hp)
    · simpa only [hn] using balance
  refine ⟨parts, hparts, ?_⟩
  refine ⟨?_, ?_, ?_, hzero, hcounts, ?_, ?_, ?_, ?_⟩
  · simpa only [start, hsum] using state
  · simpa only [start, hsum] using hn.symm
  · change ([5,13] : List ℕ).Nodup
    decide
  · simpa only [start, hsum] using (by decide : 2 ≤ 5)
  · exact hsmall
  · exact disjoint_left.mpr fun p hp hs => (mem_sdiff.mp hs).2
      ((by decide : (excluded true).toFinset ⊆ forced) hp)
  · change 2 ≤ 17
    decide

end OMA.SevenThirteen

/-! Finite certificates for the normalized exponent-seven balance. -/
namespace OMA.SevenCertificates

open ElevenCensusReplay SevenSuffix SevenCuts

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c2 : Checked :=
  direct (17, ⟨[61, 103, 127, 283, 1213, 8191], [], 576617828600397893, 60, 8192⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c3 : Checked :=
  direct (18, ⟨[61, 127, 283, 607, 823], [], 281476175241977, 49, 824⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c5 : Checked :=
  direct (15, ⟨[283, 1663, 7927, 9397, 16381], [], 147587747125172098067, 68, 16382⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c6 : Checked :=
  direct (22, ⟨[31, 37, 71, 103], [], 2155718827, 32, 104⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c8 : Checked :=
  direct (14, ⟨[131071, 170347, 210943, 249727, 262111], [], 79230079421237261176730296139, 97, 262112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c10 : Checked :=
  direct (16, ⟨[1951, 18793, 59743], [], 562954809029993, 50, 59744⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c12 : Checked :=
  direct (13, ⟨[37591, 59743, 131071, 249727, 262111], [], 4951780548244030101245602967, 93, 262112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c11 : Checked :=
  fromCuts (18, ⟨[37, 127, 1867, 1951, 8191], [], 36031063549517321, 56, 8192⟩) [c12]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c14 : Checked :=
  direct (13, ⟨[13, 1151, 15583, 16381, 131071, 150343], [], 19343413030630057861519729, 85, 150344⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c16 : Checked :=
  direct (14, ⟨[4603, 8191, 37591, 101293, 131071], [], 4835940512290240288118153, 83, 131072⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c17 : Checked :=
  direct (15, ⟨[4603, 8191, 50647, 75181], [], 36895453079925566327, 66, 75182⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c19 : Checked :=
  direct (11, ⟨[487, 16381, 75181, 478711, 524287, 4194271], [], 162259292063570881381461467516153, 108, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c21 : Checked :=
  direct (5, ⟨[12965863, 16777183, 67108351, 603213943, 1231764991], [], 2787593151134128860587141374139944685773439, 142, 1231764992⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c20 : Checked :=
  fromCuts (13, ⟨[13, 487, 4603, 16381, 75181, 131071, 524287], [], 633826834765628203311957598097, 100, 524288⟩) [c21]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c18 : Checked :=
  fromCuts (17, ⟨[13, 37, 127, 487, 4603, 16381], [], 576490648867792919, 60, 16382⟩) [c19, c20]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c23 : Checked :=
  direct (10, ⟨[4603, 8191, 4194271, 9623167, 12965047], [], 5070603243265351722147792450419, 103, 12965048⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c24 : Checked :=
  direct (13, ⟨[13, 4603, 8191, 15583, 131071, 2405791], [], 618970506754510833692208959, 90, 2405792⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c25 : Checked :=
  direct (13, ⟨[13, 4603, 8191, 75181, 131071, 1994623], [], 2475881814874255732528775789, 92, 1994624⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c26 : Checked :=
  direct (13, ⟨[13, 4603, 15583, 75181, 131071, 1048447], [], 2475880694677992307923592973, 92, 1048448⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c27 : Checked :=
  direct (14, ⟨[13, 4603, 15583, 75181, 262111], [], 4722390174514101784019, 73, 262112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c22 : Checked :=
  fromCuts (17, ⟨[13, 37, 127, 4603, 8191, 15583], [], 9223821548489045381, 64, 15584⟩) [c23, c24, c25, c26, c27]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c28 : Checked :=
  direct (17, ⟨[13, 487, 4603, 8191, 9397], [], 576464495920004627, 60, 9398⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c29 : Checked :=
  direct (17, ⟨[127, 487, 4603, 8191, 15391], [], 9223814164925864099, 64, 15392⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c15 : Checked :=
  fromCuts (19, ⟨[13, 37, 127, 487, 4603], [], 35192640795299, 46, 4604⟩) [c16, c17, c18, c22, c28, c29]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c30 : Checked :=
  direct (19, ⟨[37, 487, 1151, 3301], [], 17594813045233, 45, 3302⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c31 : Checked :=
  direct (19, ⟨[127, 487, 1151, 3847], [], 70382277399121, 47, 3848⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c13 : Checked :=
  fromCuts (21, ⟨[13, 37, 127, 487], [2], 68810290497, 37, 488⟩) [c14, c15, c30, c31]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c9 : Checked :=
  fromCuts (22, ⟨[13, 37, 61, 127], [2], 8618948091, 34, 128⟩) [c10, c11, c13]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c7 : Checked :=
  fromCuts (23, ⟨[13, 37, 61], [2], 67865733, 27, 62⟩) [c8, c9]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c4 : Checked :=
  fromCuts (24, ⟨[13, 31, 37], [2], 34489143, 26, 38⟩) [c5, c6, c7]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c33 : Checked :=
  direct (14, ⟨[127, 313, 823, 991, 4327, 8191], [], 295310230550061040007, 69, 8192⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c34 : Checked :=
  direct (14, ⟨[127, 313, 823, 4327, 7927], [], 288387724605115169, 59, 7928⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c35 : Checked :=
  direct (15, ⟨[127, 541, 823, 991, 2503], [], 36046943738369021, 56, 2504⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c37 : Checked :=
  direct (14, ⟨[271, 3301, 5023, 15607, 16381], [], 295237118096908394327, 69, 16382⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c38 : Checked :=
  direct (19, ⟨[61, 127, 157, 271, 1663], [], 140873035182119, 48, 1664⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c40 : Checked :=
  direct (17, ⟨[17, 127, 313, 524287, 810367], [], 73787184576435204151, 67, 810368⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c42 : Checked :=
  direct (15, ⟨[127, 313, 1087, 1663, 131071, 249727], [], 604470468207388541295239, 80, 249728⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c43 : Checked :=
  direct (15, ⟨[1087, 1663, 1951, 131071, 318007], [], 37779436745134576526999, 76, 318008⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c46 : Checked :=
  direct (9, ⟨[1087, 2503, 262111, 1048573, 1689607, 7995391, 67108351], [], 174224573324314933015328168447588205789197, 138, 67108352⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c47 : Checked :=
  direct (11, ⟨[61, 127, 1087, 2503, 131071, 262111, 1048573, 3405823], [], 664614294706850149187678681213886881, 120, 3405824⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c45 : Checked :=
  fromCuts (13, ⟨[61, 127, 1087, 1663, 2503, 131071, 262111, 524287], [], 162259551678471297418022106939659, 108, 524288⟩) [c46, c47]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c48 : Checked :=
  direct (13, ⟨[61, 127, 1087, 1663, 2503, 131071, 524221], [], 618971067960764803224318527, 90, 524222⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c49 : Checked :=
  direct (13, ⟨[127, 1087, 1663, 2503, 131071, 262111, 499711], [], 2535305257153784857732227724007, 102, 499712⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c44 : Checked :=
  fromCuts (17, ⟨[61, 127, 1087, 1663, 2503], [], 9008434438976597, 54, 2504⟩) [c45, c48, c49]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c41 : Checked :=
  fromCuts (19, ⟨[13, 61, 127, 313, 1087], [], 8806106089937, 44, 1088⟩) [c42, c43, c44]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c39 : Checked :=
  fromCuts (20, ⟨[13, 17, 61, 127, 313], [], 137721990367, 38, 314⟩) [c40, c41]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c51 : Checked :=
  direct (16, ⟨[79, 127, 1087, 8191, 13183, 15607], [], 4723501831094208946937, 73, 15608⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c52 : Checked :=
  direct (17, ⟨[79, 103, 127, 1087, 8191, 15607], [], 36905157293689108817, 66, 15608⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c53 : Checked :=
  direct (17, ⟨[103, 127, 1087, 1951, 8191, 10111], [], 590461953187634175929, 70, 10112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c55 : Checked :=
  direct (14, ⟨[17, 79, 127, 823, 16381, 131071, 249727, 524287], [], 10141315747682758206099190627429, 104, 524288⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c56 : Checked :=
  direct (14, ⟨[79, 823, 16381, 131071, 249727, 552703], [], 4951814815508598366375167339, 93, 552704⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c57 : Checked :=
  direct (15, ⟨[79, 127, 823, 16381, 131071, 132667], [], 604468539873860617539671, 80, 132668⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c59 : Checked :=
  direct (11, ⟨[1951, 16381, 80263, 895423, 1048573, 4194271], [], 2596148887645395875608968834508289, 112, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c60 : Checked :=
  direct (13, ⟨[17, 823, 1951, 16381, 80263, 131071, 1048573], [], 1267652541980366521579526558713, 101, 1048574⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c58 : Checked :=
  fromCuts (16, ⟨[17, 823, 1951, 16381, 80263], [], 9223482922946179411, 64, 80264⟩) [c59, c60]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c62 : Checked :=
  direct (8, ⟨[80263, 499423, 1048573, 1685503, 2096893, 2228221], [], 85070656490277489010757481031637730851, 127, 2228222⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c63 : Checked :=
  direct (15, ⟨[17, 823, 15607, 80263, 262111], [], 1180597735916997527737, 71, 262112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c65 : Checked :=
  direct (12, ⟨[823, 131071, 262111, 499423, 1114111, 1284223], [], 5192329729700655134310425028053129, 113, 1284224⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c66 : Checked :=
  direct (13, ⟨[17, 79, 127, 823, 131071, 262111, 499423, 524287], [], 324520533111675765197855703674551, 109, 524288⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c67 : Checked :=
  direct (13, ⟨[17, 79, 127, 823, 131071, 499423, 524221], [], 1237947590002999436100988603, 91, 524222⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c64 : Checked :=
  fromCuts (16, ⟨[17, 79, 127, 823, 8191, 15607, 131071], [], 604471266245665744481617, 80, 131072⟩) [c65, c66, c67]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c61 : Checked :=
  fromCuts (17, ⟨[17, 79, 127, 823, 8191, 15607], [], 4611784958119383727, 63, 15608⟩) [c62, c63, c64]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c54 : Checked :=
  fromCuts (20, ⟨[17, 61, 79, 127, 823], [], 2200607187931, 42, 824⟩) [c55, c56, c57, c58, c61]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c69 : Checked :=
  direct (12, ⟨[487, 823, 131071, 341623, 1048447, 1048573], [], 5070616752221290706182227625211, 103, 1048574⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c70 : Checked :=
  direct (12, ⟨[487, 131071, 341623, 524287, 1048447, 1685503], [], 5192313425490894810880099946657249, 113, 1685504⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c71 : Checked :=
  direct (15, ⟨[487, 823, 42703, 131071, 262111], [], 151116597448671602855951, 78, 262112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c73 : Checked :=
  direct (13, ⟨[16381, 40063, 50263, 131071, 2228221], [], 2475883940613697926027840143, 92, 2228222⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c74 : Checked :=
  direct (14, ⟨[17, 16381, 40063, 50263, 131071, 524287], [], 9903530206713371500060851157, 94, 524288⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c76 : Checked :=
  direct (13, ⟨[61, 40063, 131071, 524287, 896443, 1048447], [], 40564982148453430475391970381967, 106, 1048448⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c77 : Checked :=
  direct (14, ⟨[17, 61, 13183, 40063, 131071, 524287, 1048447], [], 10141256849874500394638108473459, 104, 1048448⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c79 : Checked :=
  direct (11, ⟨[61, 13183, 40063, 262111, 1048573, 1114111, 4194271], [], 10633825893855442390535009620640928119, 124, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c81 : Checked :=
  direct (8, ⟨[13183, 524221, 5128063, 16777183, 17825791, 31981567, 67108351], [], 5846006587165428980684228028591021736906105522013, 163, 67108352⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c82 : Checked :=
  direct (12, ⟨[17, 61, 13183, 40063, 524221, 524287, 4194271], [], 162259297100363668069887273086137, 108, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c80 : Checked :=
  fromCuts (14, ⟨[17, 61, 13183, 40063, 131071, 524221], [], 9671428517819146673653351, 84, 524222⟩) [c81, c82]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c84 : Checked :=
  direct (10, ⟨[13183, 262111, 499711, 5128063, 67108351, 142606063], [], 21778072634302427887883311696404853707569, 135, 142606064⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c85 : Checked :=
  direct (11, ⟨[17, 13183, 131071, 262111, 499711, 5128063, 16777183], [], 85070593021334406383780681922912835153, 127, 16777184⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c86 : Checked :=
  direct (11, ⟨[17, 13183, 131071, 262111, 524287, 5128063, 63963007], [], 340282387047800098214695815591703447729, 129, 63963008⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c87 : Checked :=
  direct (11, ⟨[13183, 131071, 262111, 499711, 524287, 5128063, 17825791], [], 2787593201897138735681575590461346672218591, 142, 17825792⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c88 : Checked :=
  direct (11, ⟨[13183, 131071, 262111, 524287, 5128063, 33980347], [], 10633824448552925860788329723197378277, 124, 33980348⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c83 : Checked :=
  fromCuts (14, ⟨[17, 13183, 40063, 131071, 262111, 499711], [], 39614167502524026943233424591, 96, 499712⟩) [c84, c85, c86, c87, c88]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c78 : Checked :=
  fromCuts (15, ⟨[17, 61, 13183, 40063, 131071, 262111], [], 4835723483481383526752941, 83, 262112⟩) [c79, c80, c83]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c89 : Checked :=
  direct (15, ⟨[17, 8191, 13183, 40063, 131071, 499711], [], 1237947457425191253675065071, 91, 499712⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c90 : Checked :=
  direct (15, ⟨[8191, 13183, 40063, 131071, 265471], [], 38685789735893575581318143, 86, 265472⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c75 : Checked :=
  fromCuts (18, ⟨[17, 61, 313, 8191, 13183], [], 9007564803680101, 54, 13184⟩) [c76, c77, c78, c89, c90]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c72 : Checked :=
  fromCuts (20, ⟨[17, 61, 103, 313], [], 8591983651, 34, 314⟩) [c73, c74, c75]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c68 : Checked :=
  fromCuts (21, ⟨[17, 61, 103, 157], [], 4309717039, 33, 158⟩) [c69, c70, c71, c72]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c50 : Checked :=
  fromCuts (22, ⟨[17, 61, 79, 103], [], 2168583733, 32, 104⟩) [c51, c52, c53, c54, c68]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c36 : Checked :=
  fromCuts (24, ⟨[5, 13, 17, 61], [], 17323085, 25, 62⟩) [c37, c38, c39, c50]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c92 : Checked :=
  direct (11, ⟨[127, 2143, 7927, 16381, 519943, 524287, 4194271], [], 10384595782808434519928250536801789, 114, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c93 : Checked :=
  direct (13, ⟨[103, 127, 631, 2143, 7927, 16381, 131071, 524287], [], 40564914965933801842594024954139, 106, 524288⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c94 : Checked :=
  direct (15, ⟨[631, 2143, 7927, 8191, 26161], [], 590316304466724427937, 70, 26162⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c96 : Checked :=
  direct (9, ⟨[127, 631, 7933, 16381, 882247, 1048573, 67108351], [], 166153500940019195388482163476668517, 118, 67108352⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c97 : Checked :=
  direct (9, ⟨[127, 7933, 16381, 131071, 882247, 1048573, 82706431], [], 42535296360182574646285740713731823357, 126, 82706432⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c98 : Checked :=
  direct (9, ⟨[631, 7933, 131071, 882247, 1048573, 66572383], [], 10384593807505372829506817670924713, 114, 66572384⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c100 : Checked :=
  direct (6, ⟨[127, 631, 131071, 1048573, 8123383, 33548287, 56463871, 2147483647], [], 93536104911018086172687449739261351994597806796019, 167, 2147483648⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c101 : Checked :=
  direct (6, ⟨[127, 631, 131071, 8123383, 33548287, 56463871, 2147477503], [], 89202980910318337971883866118520016296035247, 147, 2147477504⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c102 : Checked :=
  direct (6, ⟨[631, 131071, 1048573, 33548287, 56463871, 2063339281], [], 87112286043578607323996602060369545976757, 137, 2063339282⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c103 : Checked :=
  direct (7, ⟨[127, 631, 110281, 1048573, 8123383, 33548287, 67108351], [], 43556143165255230241831592084192864047307, 136, 67108352⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c99 : Checked :=
  fromCuts (11, ⟨[127, 631, 16381, 110281, 131071, 524287, 1015423], [], 2596151352699612804355077130809779, 112, 1015424⟩) [c100, c101, c102, c103]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c95 : Checked :=
  fromCuts (19, ⟨[31, 67, 127, 631, 823], [], 35204853003539, 46, 824⟩) [c96, c97, c98, c99]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c105 : Checked :=
  direct (12, ⟨[313, 991, 2143, 13183, 524287, 1048447, 4194271], [], 5192297843463248204047601782921241, 113, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c107 : Checked :=
  direct (13, ⟨[67, 991, 8191, 13183, 131071, 160183], [], 38686175220139187721121541, 86, 160184⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c108 : Checked :=
  direct (13, ⟨[67, 991, 13183, 20023, 131071, 262111], [], 154745076550077813779432741, 88, 262112⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c111 : Checked :=
  direct (4, ⟨[16381, 524287, 2029567, 41007103, 536866807, 2147483647, 28943942527], [], 6129982164057032866387744152445558348014525278046118757, 183, 28943942528⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c110 : Checked :=
  fromCuts (11, ⟨[103, 991, 16381, 20023, 131071, 274423, 524287], [], 162259364268349022750562022114853, 108, 524288⟩) [c111]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c109 : Checked :=
  fromCuts (16, ⟨[67, 103, 991, 2503, 16381], [], 72064282195563641, 57, 16382⟩) [c110]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c106 : Checked :=
  fromCuts (18, ⟨[67, 103, 991, 2503], [], 4399260252461, 43, 2504⟩) [c107, c108, c109]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c113 : Checked :=
  direct (12, ⟨[313, 3967, 16381, 1685503, 2195383], [], 19342824812421991865522243, 85, 2195384⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c114 : Checked :=
  direct (12, ⟨[313, 16381, 274423, 1685503, 2031103], [], 1237940742386894036170617347, 91, 2031104⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c115 : Checked :=
  direct (15, ⟨[67, 823, 3967, 16381, 40063], [], 36893838222908579537, 66, 40064⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c116 : Checked :=
  direct (15, ⟨[823, 3967, 16381, 41941], [], 576466866516210377, 60, 41942⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c118 : Checked :=
  direct (13, ⟨[31, 20023, 110281, 131071, 1048573], [], 2417853280972147660743443, 82, 1048574⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c120 : Checked :=
  direct (9, ⟨[131071, 160183, 7058047, 16252861, 16777183], [], 10384595107768637044385054608582661, 114, 16777184⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c121 : Checked :=
  direct (12, ⟨[67, 823, 160183, 253951, 524287, 4194271], [], 1267650956905706495972497143917, 101, 4194272⟩) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c119 : Checked :=
  fromCuts (16, ⟨[31, 67, 823, 20023, 131071], [], 1152936040432781651, 61, 131072⟩) [c120, c121]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c117 : Checked :=
  fromCuts (18, ⟨[31, 67, 823, 2503], [], 1099588792541, 41, 2504⟩) [c118, c119]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c112 : Checked :=
  fromCuts (19, ⟨[31, 67, 313, 823], [], 137503512611, 38, 824⟩) [c113, c114, c115, c116, c117]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c104 : Checked :=
  fromCuts (21, ⟨[31, 67, 103, 157], [], 8631901919, 34, 158⟩) [c105, c106, c112]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c91 : Checked :=
  fromCuts (24, ⟨[5, 13, 31, 67], [], 34696285, 26, 68⟩) [c92, c93, c94, c95, c104]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c32 : Checked :=
  fromCuts (26, ⟨[5, 13, 17], [], 283985, 19, 18⟩) [c33, c34, c35, c36, c91]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def c1 : Checked :=
  fromCuts (27, ⟨[5, 13], [2], 150345, 18, 17⟩) [c2, c3, c4, c32]
    (by decide +kernel)

theorem closedTwo : replay true 27 (start true [2]) = true := c1.verified

end OMA.SevenCertificates

/-! Rule out the allocation in which a single remaining successor supplies
both factors of three. -/
namespace OMA.SevenThirteen

open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem no_single_supplier {a : ℕ} {P : Finset ℕ} (ha : 64≤a) (hres : a % 16 = 8)
    (primes : ∀ p ∈ P,p.Prime ∧ p≠2 ∧ p≠3)
    (sub : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (no257 : ∀ p ∈ P, ¬257∣p+1)
    (h : (2^a+1)*2188*(∏ p ∈ P,(p+1)) = 2^(a+1)*2187*(∏ p ∈ P,p))
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (single : ∃ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ∧ 9∣q+1) :
    False := by
  obtain ⟨parts, types, r⟩ := initial_state hres primes sub no257 h h5 h7 h13
  let S := P \ ({5,7,11,13,23,43,137,257,547} : Finset ℕ)
  change Realizes true a (start true parts) S at r
  rcases types with rfl | rfl
  · exact SevenSuffix.replay_sound ha _ _ _ SevenCertificates.closedTwo r
  · obtain ⟨q,qP,qFresh,h9⟩ := single
    have hq : q ∈ S := Finset.mem_sdiff.mpr ⟨qP,qFresh⟩
    have hge : 2≤cost q := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp h9
    have hle := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hq
    have total := r.state.total
    change (∑ p ∈ S,cost p) = 2 at total
    have eq : cost q = 2 := by omega
    have cnt := count_pos hq
    rw [eq] at cnt
    have exact_zero : count S 2 = 0 := (r.counts 2 (by decide)).symm
    omega

end OMA.SevenThirteen

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H1 := by
  intro a P ha ha16 _ _ hP hsub havoids hbal h5 h7 h13 _ hcase
  exact OMA.SevenThirteen.no_single_supplier ha ha16 hP hsub (fun p hp => (havoids p hp).1) hbal h5 h7 h13 hcase
