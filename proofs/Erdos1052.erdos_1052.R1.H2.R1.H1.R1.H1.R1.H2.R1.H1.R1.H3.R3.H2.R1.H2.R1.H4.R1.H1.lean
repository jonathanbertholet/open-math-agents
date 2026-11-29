import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1

-- Credit: @jonathanbertholet

/-! The least prime in the four-unit-valuation branch is 47, 61, 73, or 127.
The verified extended-horizon checker comes from @kaleidoKurt's PR #67114.
For the range starting at 137, the certificate checks 71 states in
20 blocks. The first finite window handles all smaller possibilities. -/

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
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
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
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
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
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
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

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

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

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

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

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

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

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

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

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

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
finite path argument follows PR #42675 and the Graham path inequality path_bound.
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
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

def threshold : ℕ := 2^262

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

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

private def rowTree64 : Cache := (row 549 6 [1,3,4] (row 73 47 [7,11,19] (row 31 37 [1,5,7,11,13,23,33,35,37] (row 9 43 [1,3,7,13,15,21,43] (leaf 1 53 [1,2,3,5,7,13,17,19,31]) (leaf 23 38 [4,6,12])) (row 61 9 [3,5,9] (leaf 37 40 [1]) (leaf 71 44 [2,14]))) (row 283 26 [11] (row 207 31 [2,9,12,17,20,21] (leaf 127 39 [25]) (leaf 279 33 [1,4,12,29])) (row 367 15 [1,5] (leaf 333 26 [3,8,11]) (leaf 487 12 [5])))) (row 1097 8 [4,6] (row 713 16 [2,6,10] (row 639 27 [1,4,13,15,24] (leaf 557 6 []) (leaf 657 32 [5,10,16,29,30])) (row 851 12 [] (leaf 733 28 [19]) (leaf 991 39 [3,11]))) (row 1277 24 [2,4,6,14,18] (row 1147 31 [1,9,17,25] (leaf 1143 32 [4,12,19,31]) (leaf 1151 29 [2,10])) (row 1633 24 [3,15,19] (leaf 1471 40 [13]) (leaf 1679 27 [4,8,20])))))
private def rowTree65 : Cache := (row 5701 26 [5,21] (row 2921 29 [10] (row 2547 7 [4] (row 2263 9 [] (leaf 2201 26 [2,6,26]) (leaf 2293 8 [])) (row 2663 21 [2,8,14] (leaf 2627 29 [6,10,22,28]) (leaf 2851 12 [1,3]))) (row 4383 8 [] (row 3937 28 [1,13] (leaf 3303 5 [3]) (leaf 3967 24 [1,5,9,17])) (row 4603 36 [] (leaf 4463 20 [2,6,12,14]) (leaf 4699 27 [1,3,15])))) (row 8773 13 [3] (row 7873 24 [3,11] (row 6597 16 [2,12,13] (leaf 6417 10 [2,6]) (leaf 7659 5 [5])) (row 7933 27 [3,7] (leaf 7927 22 [21]) (leaf 8191 37 [1,5,7,37]))) (row 9271 31 [1,3,15,31] (row 8919 31 [1,7,28,31] (leaf 8803 10 [3]) (leaf 9017 28 [2,4,10,16])) (row 9397 18 [1,9] (leaf 9343 32 [15]) .nil))))
private def rowTree32 : Cache := row 1951 6 [3] rowTree64 rowTree65
private def rowTree66 : Cache := (row 18287 27 [8,12,18] (row 13579 9 [3] (row 10651 20 [11] (row 10359 17 [1,9,11,12] (leaf 10323 12 [11]) (leaf 10471 16 [11])) (row 13063 18 [7] (leaf 11743 20 []) (leaf 13239 25 []))) (row 16381 28 [11] (row 15111 19 [2,5,9,10] (leaf 14697 5 [2,5]) (leaf 15583 20 [7])) (row 17851 23 [5,17] (leaf 17837 30 [2,8]) (leaf 18019 6 [1])))) (row 22723 9 [] (row 20367 6 [] (row 18793 30 [3] (leaf 18541 33 [7,9,13,15,17,23,27,29]) (leaf 19809 8 [8])) (row 20717 11 [] (leaf 20637 4 []) (leaf 21023 20 [6,18]))) (row 25659 3 [] (row 22807 5 [1] (leaf 22793 25 [4,8,16]) (leaf 23643 19 [6,11,14])) (row 26289 23 [11,12,23] (leaf 25667 13 [2,4,10,12]) (leaf 26387 14 [8])))))
private def rowTree67 : Cache := (row 45601 22 [7] (row 36067 8 [] (row 35433 25 [2,3,10,16] (row 27121 14 [3,5,7] (leaf 26863 11 [11]) (leaf 29371 17 [1,3,5,7])) (row 35703 7 [2] (leaf 35681 11 [6]) (leaf 36037 13 [1,5]))) (row 40167 8 [8] (row 37591 18 [1,7,13] (leaf 36667 21 [5,17]) (leaf 39587 9 [])) (row 42291 16 [5] (leaf 41427 27 [2,5,8,13,14,17,26]) (leaf 42587 10 [2,10])))) (row 60443 11 [2,8] (row 51309 20 [9,11] (row 45631 13 [7] (leaf 45613 9 []) (leaf 47249 6 [])) (row 54427 25 [13] (leaf 52049 5 []) (leaf 58741 10 []))) (row 63487 30 [] (row 62983 25 [] (leaf 61249 9 [1,5,9]) (leaf 63463 26 [])) (row 70857 18 [] (leaf 70423 19 [7]) .nil))))
private def rowTree33 : Cache := row 26473 21 [11] rowTree66 rowTree67
private def rowTree16 : Cache := row 10223 23 [4,12,20] rowTree32 rowTree33
private def rowTree68 : Cache := (row 85247 26 [14,16] (row 75181 22 [5,7,19] (row 72343 23 [11,15] (row 71397 15 [5,9] (leaf 71347 17 [9]) (leaf 72073 5 [])) (row 73727 34 [8,24] (leaf 73719 21 [3,13]) (leaf 74167 21 [13,21]))) (row 83439 20 [4] (row 81437 16 [2,4] (leaf 81153 14 [7]) (leaf 81727 17 [])) (row 84087 24 [5,13,16,18] (leaf 84023 14 []) (leaf 84573 10 [])))) (row 105983 33 [2,6,10] (row 102649 11 [1,5] (row 91241 17 [] (leaf 90551 9 [2,6]) (leaf 94207 25 [])) (row 104441 34 [2,10] (leaf 103861 7 [1,3]) (leaf 105869 24 []))) (row 122497 21 [] (row 108077 5 [] (leaf 107383 22 []) (leaf 117567 8 [4])) (row 126943 26 [7,11,15] (leaf 125857 18 [17]) (leaf 131071 34 [5,9,19,23])))))
private def rowTree69 : Cache := (row 165707 13 [] (row 147429 23 [9] (row 142811 5 [] (row 141731 15 [6,10] (leaf 140863 17 []) (leaf 142693 9 [])) (row 145669 17 [1,11,17] (leaf 144271 28 [19]) (leaf 146177 14 [2,8,10]))) (row 160659 18 [] (row 150343 19 [3] (leaf 149503 27 [23]) (leaf 160533 13 [3,6,10,12])) (row 163567 13 [1,5,13] (leaf 162179 4 []) (leaf 164583 18 [])))) (row 186817 26 [5,17] (row 181079 10 [4] (row 168127 22 [1,13] (leaf 166869 28 [1,4,16]) (leaf 169137 26 [8])) (row 182431 20 [9,15] (leaf 182321 13 []) (leaf 182459 11 []))) (row 205137 17 [10] (row 189073 11 [7] (leaf 188393 19 []) (leaf 189207 6 [])) (row 207391 7 [] (leaf 205297 7 []) .nil))))
private def rowTree34 : Cache := row 140247 10 [] rowTree68 rowTree69
private def rowTree70 : Cache := (row 281657 9 [2,4] (row 241767 4 [] (row 216967 25 [13,25] (row 213233 15 [] (leaf 210937 11 [5]) (leaf 214889 24 [4,12])) (row 237483 7 [2,4,7] (leaf 235129 7 [3]) (leaf 238257 6 [1,4]))) (row 253951 25 [1,5,7,17,25] (row 244089 8 [] (leaf 241771 10 [1,3]) (leaf 253921 14 [])) (row 279527 19 [4,6,14] (leaf 262111 31 [1,21,31]) (leaf 280453 6 [3])))) (row 303067 26 [9] (row 289633 8 [] (row 285631 16 [1,3,7,13] (leaf 283463 11 [2,6]) (leaf 289591 4 [])) (row 291337 10 [] (leaf 291301 6 [1]) (leaf 294911 27 []))) (row 325733 8 [4] (row 321129 5 [] (leaf 316913 15 []) (leaf 324333 6 [])) (row 327133 15 [] (leaf 325747 12 []) .nil))))
private def rowTree71 : Cache := (row 476491 6 [1] (row 410251 10 [] (row 362203 6 [] (row 336253 24 [] (leaf 333737 18 [2,4]) (leaf 338201 9 [2])) (row 376763 20 [12] (leaf 364687 22 [1]) (leaf 404771 15 []))) (row 423931 21 [17,21] (row 417763 27 [3,11] (leaf 410409 11 [3,8,9]) (leaf 420601 21 [7,19])) (row 429823 19 [3] (leaf 426443 20 [20]) (leaf 432239 10 [4])))) (row 524221 27 [19,27] (row 489843 12 [2,3,6] (row 483529 9 [] (leaf 476513 9 []) (leaf 483551 16 [14])) (row 507811 11 [5] (leaf 503809 9 [5]) (leaf 507901 25 [19]))) (row 566847 13 [5] (row 558983 6 [] (leaf 524287 28 [1,5]) (leaf 566801 13 [2])) (row 571167 20 [1,9,10,13] (leaf 570743 14 [2]) .nil))))
private def rowTree35 : Cache := row 333629 19 [] rowTree70 rowTree71
private def rowTree17 : Cache := row 207439 16 [7] rowTree34 rowTree35
private def rowTree8 : Cache := row 71343 18 [3] rowTree16 rowTree17
private def rowTree72 : Cache := (row 663543 25 [6,11,24] (row 581561 24 [] (row 576571 5 [] (row 571383 15 [8] (leaf 571261 20 [3,7,9]) (leaf 574729 5 [1])) (row 579109 19 [1,3,9] (leaf 578671 7 [1,7]) (leaf 579583 11 [3,11]))) (row 597943 21 [] (row 587263 18 [] (leaf 584581 24 [21]) (leaf 589751 21 [10])) (row 642123 14 [7,10,11] (leaf 606097 10 []) (leaf 651087 14 [1,2,4,8,10])))) (row 730111 17 [5,9] (row 681727 17 [] (row 667503 17 [2] (leaf 667187 12 [4,6]) (leaf 672767 26 [2,24])) (row 724027 9 [1,9] (leaf 681983 21 []) (leaf 729373 22 []))) (row 843683 6 [2] (row 756207 6 [5] (leaf 732933 3 []) (leaf 814959 3 [3])) (row 847871 18 [] (leaf 847863 22 [3,4,7,10,15]) (leaf 864593 4 [])))))
private def rowTree73 : Cache := (row 1142333 23 [4,12] (row 1007491 19 [7] (row 953847 11 [1,4,6] (row 939969 10 [1,4] (leaf 939871 8 [7]) (leaf 952821 19 [15,19])) (row 976319 9 [] (leaf 966447 19 [5,16,17]) (leaf 1006729 8 [1,7]))) (row 1048573 25 [11,23] (row 1040257 22 [17] (leaf 1015423 21 [3]) (leaf 1048447 27 [1,13,17])) (row 1133851 10 [1,5] (leaf 1132713 13 [11]) (leaf 1141631 18 [])))) (row 1165321 6 [1] (row 1157341 13 [] (row 1142783 15 [4,12] (leaf 1142487 3 []) (leaf 1153183 7 [])) (row 1163051 18 [] (leaf 1158217 16 []) (leaf 1163263 22 [7]))) (row 1186561 20 [13,17] (row 1178623 21 [19] (leaf 1173343 7 [3,7]) (leaf 1179639 21 [])) (row 1202743 19 [3] (leaf 1195813 18 [7]) .nil))))
private def rowTree36 : Cache := row 867871 8 [3] rowTree72 rowTree73
private def rowTree74 : Cache := (row 1352803 14 [] (row 1311021 2 [] (row 1302101 14 [6] (row 1284263 12 [2] (leaf 1284237 4 [1,2]) (leaf 1298439 14 [7])) (row 1302991 17 [] (leaf 1302173 13 []) (leaf 1303123 12 [3]))) (row 1334951 18 [] (row 1334303 23 [6,8,18] (leaf 1325663 15 [2]) (leaf 1334947 13 [5])) (row 1345471 19 [17,19] (leaf 1335023 15 []) (leaf 1345527 17 [1,2,8,10,14,17])))) (row 1640981 13 [6] (row 1512341 3 [] (row 1353311 13 [] (leaf 1353087 7 [1]) (leaf 1448609 17 [])) (row 1513151 9 [] (leaf 1513143 16 [3,7]) (leaf 1640889 5 [1]))) (row 1681353 16 [10,16] (row 1663889 17 [4] (leaf 1641879 16 [4,16]) (leaf 1672063 14 [])) (row 1688347 8 [] (leaf 1687237 12 [1]) .nil))))
private def rowTree75 : Cache := (row 2031103 17 [3] (row 1932529 9 [3,5] (row 1879937 6 [2] (row 1705841 6 [] (leaf 1695721 19 [1,3,5,13]) (leaf 1729163 5 [])) (row 1907693 6 [] (leaf 1881031 8 [1]) (leaf 1919097 12 [4,9,10]))) (row 1959371 8 [2] (row 1934167 10 [5] (leaf 1934001 18 [5,7,11]) (leaf 1952703 19 [])) (row 1994623 21 [7,11] (leaf 1959967 22 []) (leaf 2029567 22 [5])))) (row 2284703 19 [4,16] (row 2267077 11 [] (row 2096893 25 [] (leaf 2080387 17 [5,13]) (leaf 2265299 18 [8])) (row 2267701 9 [] (leaf 2267203 12 []) (leaf 2282971 11 [3,7,9]))) (row 2330371 8 [1] (row 2285537 18 [6] (leaf 2285047 20 [13]) (leaf 2285559 20 [7,12,13])) (row 2349019 19 [] (leaf 2330611 17 [5,15]) .nil))))
private def rowTree37 : Cache := row 1695537 9 [] rowTree74 rowTree75
private def rowTree18 : Cache := row 1267767 5 [2] rowTree36 rowTree37
private def rowTree76 : Cache := (row 2727899 24 [12,16] (row 2669921 11 [] (row 2604347 6 [] (row 2405791 7 [1] (leaf 2373247 19 [1]) (leaf 2570679 6 [5])) (row 2654199 16 [7] (leaf 2642657 12 [2,4,6]) (leaf 2669903 15 []))) (row 2691053 14 [2] (row 2690047 16 [1] (leaf 2670011 18 [10,14]) (leaf 2690783 32 [24,32])) (row 2706173 8 [] (leaf 2691067 20 [5,13]) (leaf 2727603 4 [])))) (row 3023899 12 [] (row 2991103 27 [3,11] (row 2919689 13 [8] (leaf 2894711 11 []) (leaf 2920417 5 [])) (row 3003633 9 [2,7,8] (leaf 3002661 8 [3]) (leaf 3014633 21 [2,10]))) (row 3282183 12 [] (row 3237671 15 [10] (leaf 3026277 20 []) (leaf 3259709 6 [4])) (row 3342103 12 [3,7] (leaf 3318233 12 []) (leaf 3362071 9 [])))))
private def rowTree77 : Cache := (row 4063201 19 [1] (row 3759867 8 [] (row 3438569 15 [8] (row 3391441 17 [5,11] (leaf 3390867 6 []) (leaf 3438223 19 [11])) (row 3642939 9 [4,8] (leaf 3438583 19 []) (leaf 3692259 5 []))) (row 3837987 16 [8,16] (row 3811261 8 [3,5] (leaf 3785409 7 [3,4]) (leaf 3815379 13 [1,7])) (row 3868407 13 [9] (leaf 3864317 18 [12]) (leaf 3918743 9 [])))) (row 4570087 16 [5] (row 4472431 15 [5,15] (row 4471793 19 [6,18] (leaf 4194271 31 [3,15]) (leaf 4472401 6 [3])) (row 4507577 18 [] (leaf 4506511 10 [9]) (leaf 4566271 21 [3,5,7]))) (row 4632871 18 [1,3,15] (row 4597759 8 [1,7] (leaf 4571109 12 []) (leaf 4632799 17 [])) (row 4636663 14 [7] (leaf 4635823 7 []) .nil))))
private def rowTree38 : Cache := row 3374473 17 [11] rowTree76 rowTree77
private def rowTree78 : Cache := (row 5211981 5 [1,2] (row 4849627 19 [17] (row 4718583 22 [3,4,19] (row 4717989 19 [1,4,5,11,17] (leaf 4681727 21 [4,14,16]) (leaf 4717997 21 [12])) (row 4811263 15 [] (leaf 4746493 18 [7]) (leaf 4811647 8 []))) (row 5208331 11 [] (row 5136913 10 [3] (leaf 5070577 7 [5]) (leaf 5141079 4 [1])) (row 5211931 11 [3] (leaf 5211727 8 [1]) (leaf 5211937 8 [])))) (row 5302651 16 [5] (row 5234687 11 [6] (row 5234143 7 [7] (leaf 5234049 2 [1]) (leaf 5234617 28 [1,9])) (row 5261229 20 [] (leaf 5244047 10 []) (leaf 5285367 8 []))) (row 5339791 14 [] (row 5307759 18 [9,12] (leaf 5303807 8 [4]) (leaf 5338027 16 [])) (row 5381487 11 [6] (leaf 5380093 16 []) .nil))))
private def rowTree79 : Cache := (row 6782953 20 [] (row 6052537 17 [1] (row 5836927 24 [9] (row 5791327 15 [1,5] (leaf 5382107 13 []) (leaf 5835007 18 [])) (row 5978143 18 [7] (leaf 5840873 9 [8]) (leaf 6028553 14 []))) (row 6725977 8 [1] (row 6137847 6 [] (leaf 6054903 11 [11]) (leaf 6564357 9 [9])) (row 6782903 19 [10] (leaf 6755071 13 []) (leaf 6782911 17 [13])))) (row 7736759 6 [] (row 7630757 13 [2,4] (row 6912229 16 [] (leaf 6877111 16 [3,9]) (leaf 6942967 12 [])) (row 7675243 6 [] (leaf 7630839 8 [1]) (leaf 7675951 6 []))) (row 8062849 23 [3,9,17] (row 7837483 14 [11] (leaf 7810839 4 [1]) (leaf 8059801 19 [])) (row 8123383 21 [] (leaf 8117281 14 []) .nil))))
private def rowTree39 : Cache := row 5382071 16 [] rowTree78 rowTree79
private def rowTree19 : Cache := row 4681471 20 [9,15,17] rowTree38 rowTree39
private def rowTree9 : Cache := row 2358999 21 [1,4,5,12,13,17] rowTree18 rowTree19
private def rowTree4 : Cache := row 571231 20 [15] rowTree8 rowTree9
private def rowTree80 : Cache := (row 9362313 11 [7] (row 9070783 12 [] (row 9012953 19 [2,10,16] (row 8126431 23 [1,3,5,15,17,19] (leaf 8126401 18 [1]) (leaf 8697287 15 [])) (row 9061823 3 [] (leaf 9061069 10 [3,5,7]) (leaf 9067419 4 []))) (row 9195517 19 [9] (row 9142241 4 [] (leaf 9138807 13 [2,6,8]) (leaf 9187561 11 [3])) (row 9265741 16 [3,13,15] (leaf 9233407 17 []) (leaf 9306041 20 [2])))) (row 9492991 19 [15] (row 9396187 16 [1] (row 9386743 11 [3] (leaf 9363329 18 []) (leaf 9395077 8 [])) (row 9436023 23 [4,16,19] (leaf 9435977 15 [2,8]) (leaf 9437157 20 [1,16]))) (row 9623167 9 [] (row 9621943 8 [] (leaf 9568183 21 []) (leaf 9623161 11 [3,7])) (row 10274111 7 [] (leaf 9698107 19 [1,5]) (leaf 10274679 11 [])))))
private def rowTree81 : Cache := (row 10764211 16 [5] (row 10469367 12 [9,10,12] (row 10417391 12 [10] (row 10379329 10 [7] (leaf 10342499 9 []) (leaf 10387583 12 [12])) (row 10424983 8 [] (leaf 10423843 17 [3]) (leaf 10469233 21 [15,19]))) (row 10674353 10 [2] (row 10605311 17 [6,14] (leaf 10570627 14 []) (leaf 10607607 13 [8])) (row 10753793 9 [] (leaf 10679049 15 [5,8,12]) (leaf 10762317 12 [2,4,12])))) (row 11964289 12 [1,7] (row 11581183 4 [] (row 10826369 19 [] (leaf 10824687 12 [9,10]) (leaf 10911707 13 [6,10])) (row 11669443 17 [3] (leaf 11582653 12 [11]) (leaf 11681723 7 []))) (row 12014559 10 [8] (row 12008727 13 [1,5] (leaf 12007273 14 []) (leaf 12014523 5 [])) (row 12048961 18 [1,17] (leaf 12015207 8 []) .nil))))
private def rowTree40 : Cache := row 10280997 16 [2,12] rowTree80 rowTree81
private def rowTree82 : Cache := (row 13564273 9 [] (row 12952601 13 [] (row 12105073 13 [11] (row 12058531 16 [15] (leaf 12057083 16 [2,10]) (leaf 12058601 16 [])) (row 12259301 5 [2] (leaf 12105143 12 []) (leaf 12950653 11 []))) (row 13264007 17 [] (row 13138313 6 [] (leaf 13127089 6 [5]) (leaf 13139003 11 [8])) (row 13459841 5 [] (leaf 13445363 17 [8,10]) (leaf 13516193 5 [])))) (row 15038033 7 [] (row 13743553 14 [7] (row 13565807 17 [2,4,16] (leaf 13565767 17 []) (leaf 13637641 14 [])) (row 14768829 9 [1,3,8] (leaf 13752689 9 []) (leaf 14975001 4 []))) (row 15473641 13 [] (row 15261551 12 [2,6] (leaf 15261489 14 [1,11,13]) (leaf 15457231 12 [])) (row 15679721 10 [] (leaf 15557119 14 []) .nil))))
private def rowTree83 : Cache := (row 18266103 18 [16] (row 16646017 20 [1,9] (row 16250851 16 [] (row 16233571 14 [] (leaf 16123903 14 []) (leaf 16248703 18 [7])) (row 16252861 18 [] (leaf 16252801 17 [17]) (leaf 16252897 12 [1]))) (row 17951607 16 [10] (row 17889601 6 [] (leaf 16777183 26 []) (leaf 17889727 15 [1,9])) (row 18122417 17 [4,10] (leaf 18030521 9 []) (leaf 18139103 12 [2,6,10])))) (row 18792373 14 [3] (row 18374131 17 [3,15] (row 18280447 8 [1] (leaf 18277327 22 [1,13]) (leaf 18284527 7 [])) (row 18723483 9 [7] (leaf 18609881 20 [6]) (leaf 18792337 11 [5]))) (row 18874313 16 [2,6,10,16] (row 18872037 20 [1,12] (leaf 18854531 6 []) (leaf 18874111 22 [5])) (row 18986881 14 [3] (leaf 18874367 20 [2,10]) .nil))))
private def rowTree41 : Cache := row 16121761 8 [] rowTree82 rowTree83
private def rowTree20 : Cache := row 12050431 30 [1] rowTree40 rowTree41
private def rowTree84 : Cache := (row 21813247 5 [1,5] (row 20938681 7 [] (row 20387691 6 [1] (row 19396213 15 [] (leaf 19396177 15 [5]) (leaf 19398619 17 [13])) (row 20565423 9 [3] (leaf 20562327 6 [1]) (leaf 20833793 10 []))) (row 21359223 12 [2,8] (row 21141171 9 [] (leaf 20938751 13 []) (leaf 21352129 14 [1])) (row 21517757 13 [4,10] (leaf 21444571 4 []) (leaf 21528503 21 [])))) (row 24096451 14 [13] (row 23928823 17 [] (row 23925911 8 [] (leaf 21820787 13 []) (leaf 23928577 25 [1,13])) (row 24029127 11 [6] (leaf 24017453 8 []) (leaf 24030099 6 [3]))) (row 24117179 18 [] (row 24100861 22 [17] (leaf 24097921 21 []) (leaf 24114281 14 [])) (row 24219477 5 [] (leaf 24210423 5 []) (leaf 24219603 10 [])))))
private def rowTree85 : Cache := (row 30522969 11 [11] (row 26900177 7 [] (row 26283007 8 [] (row 26258821 13 [5,13] (leaf 26257513 6 []) (leaf 26270207 6 [])) (row 26622223 10 [] (leaf 26622151 13 [7]) (leaf 26736823 18 [11]))) (row 27131903 9 [] (row 27108329 12 [4] (leaf 26919927 19 [14]) (leaf 27131697 6 [1,4])) (row 27290903 16 [2,12] (leaf 27273811 12 [3]) (leaf 27503699 13 [8])))) (row 31114469 10 [8] (row 30926303 17 [] (row 30703781 9 [] (leaf 30522977 8 [4]) (leaf 30703873 7 [])) (row 30947121 6 [1] (leaf 30946963 7 [7]) (leaf 30947247 8 [1]))) (row 32251903 12 [] (row 32247967 7 [] (leaf 31349951 7 []) (leaf 32251777 13 [13])) (row 32505727 19 [] (leaf 32501857 14 [1]) .nil))))
private def rowTree42 : Cache := row 26052399 3 [] rowTree84 rowTree85
private def rowTree86 : Cache := (row 36555263 12 [4] (row 36060971 12 [] (row 33548287 28 [] (row 33288097 19 [] (leaf 32505793 12 []) (leaf 33292033 14 [])) (row 35779453 11 [3] (leaf 33554167 28 [5]) (leaf 36051811 8 [3,5]))) (row 36530167 25 [21] (row 36275137 9 [1,5,9] (leaf 36061153 10 []) (leaf 36529663 8 [])) (row 36555227 10 [] (leaf 36554653 22 []) (leaf 36555247 13 [])))) (row 37421311 11 [5] (row 37062967 16 [] (row 36560893 11 [7] (leaf 36560767 12 [5]) (leaf 36568809 16 [15])) (row 37224163 17 [3,15] (leaf 37219691 15 [6]) (leaf 37224377 16 [16]))) (row 37744073 17 [14] (row 37743907 18 [9] (leaf 37453697 19 [2]) (leaf 37743983 17 [8,14])) (row 37748663 13 [] (leaf 37748439 19 [16]) .nil))))
private def rowTree87 : Cache := (row 41873407 13 [] (row 41096439 8 [3] (row 38792539 18 [1,9,15] (row 38273023 18 [] (leaf 38272951 20 [5,7,15]) (leaf 38489509 14 [])) (row 40568193 9 [4] (leaf 38797201 16 [3,7]) (leaf 41095303 12 []))) (row 41695673 8 [2] (row 41124653 7 [] (leaf 41123987 9 []) (leaf 41695191 14 [1,2])) (row 41697809 7 [] (leaf 41695839 5 []) (leaf 41872321 12 [1])))) (row 42704257 14 [1,13] (row 42461973 9 [2] (row 42135543 8 [7] (leaf 42133239 14 [11,13]) (leaf 42282511 7 [])) (row 42697411 11 [] (leaf 42466751 16 []) (leaf 42704131 17 []))) (row 43040731 15 [1,9] (row 42718437 10 [10] (leaf 42718303 15 []) (leaf 43005829 20 [1,3])) (row 43051823 5 [] (leaf 43049267 5 []) .nil))))
private def rowTree43 : Cache := row 38268133 9 [] rowTree86 rowTree87
private def rowTree21 : Cache := row 32505763 17 [] rowTree42 rowTree43
private def rowTree10 : Cache := row 19134103 19 [7] rowTree20 rowTree21
private def rowTree88 : Cache := (row 52101877 3 [] (row 47857153 12 [] (row 46315249 11 [] (row 43609051 4 [] (leaf 43299071 6 [6]) (leaf 43646643 9 [4,6,7,8])) (row 46696891 9 [9] (leaf 46680041 13 [6]) (leaf 47848901 7 []))) (row 48228539 16 [] (row 48058119 6 [] (leaf 48042243 8 [6]) (leaf 48228331 19 [11])) (row 48420837 12 [4,8,10] (leaf 48420793 15 [11]) (leaf 48438639 7 [])))) (row 54216703 7 [] (row 53803287 8 [1] (row 53055901 10 [] (leaf 52515063 13 [2,10,11]) (leaf 53572297 5 [])) (row 53839237 4 [] (leaf 53836927 14 []) (leaf 53839871 9 [2]))) (row 54584681 5 [] (row 54263071 14 [7] (leaf 54256977 8 []) (leaf 54263227 16 [])) (row 55016887 16 [] (leaf 54587521 9 [7]) (leaf 55296361 8 [])))))
private def rowTree89 : Cache := (row 65003683 10 [3] (row 61894541 7 [] (row 61888031 11 [] (row 61410253 12 [] (leaf 61046199 5 []) (leaf 61410977 9 [4,6])) (row 61894219 5 [] (leaf 61893999 8 [3,4]) (leaf 61894493 9 []))) (row 64502791 15 [15] (row 62210061 5 [] (leaf 61894583 8 []) (leaf 62486703 9 [6])) (row 64946143 21 [15] (leaf 64503427 16 [1,13]) (leaf 64979203 13 [])))) (row 72493433 13 [8,12] (row 66576067 17 [5] (row 65011447 16 [5,9] (leaf 65003713 15 [7]) (leaf 66572383 17 [])) (row 67108351 22 [3,15] (leaf 66584449 18 []) (leaf 72488551 4 []))) (row 72565641 6 [] (row 72546337 12 [] (leaf 72538209 11 [1,4,7]) (leaf 72550147 13 [])) (row 73108403 6 [] (leaf 73063457 18 [2,8,14]) .nil))))
private def rowTree44 : Cache := row 61046127 16 [4,16] rowTree88 rowTree89
private def rowTree90 : Cache := (row 75487967 12 [] (row 74439737 12 [2,10] (row 73546843 12 [] (row 73137879 16 [9] (leaf 73137609 11 []) (leaf 73500487 7 [])) (row 74125879 11 [3,7] (leaf 73858247 12 []) (leaf 74125927 15 [5]))) (row 74903551 14 [] (row 74582401 9 [3,5] (leaf 74448683 17 [4,8]) (leaf 74898377 6 [2])) (row 75483647 16 [10] (leaf 74907631 16 [5,11]) (leaf 75487823 16 [12,16])))) (row 77585077 20 [] (row 75938761 12 [9] (row 75497327 15 [2] (leaf 75497251 17 []) (leaf 75497467 24 [])) (row 76545829 14 [3] (leaf 76536631 18 [9]) (leaf 77585041 13 [9]))) (row 83390381 10 [2] (row 82688049 6 [5] (leaf 81549621 7 []) (leaf 83390309 13 [4])) (row 83391457 10 [] (leaf 83390743 16 []) .nil))))
private def rowTree91 : Cache := (row 87282963 8 [] (row 85436919 16 [1,8] (row 84565683 8 [] (row 84269961 4 [2] (leaf 83754369 3 [3]) (leaf 84564869 8 [])) (row 85408513 9 [7] (leaf 85395391 11 [9]) (leaf 85436891 15 [2,14]))) (row 86113647 10 [5] (row 86011657 18 [] (leaf 85441409 18 []) (leaf 86081461 19 [9,11])) (row 86597487 5 [] (leaf 86114143 13 [7,11]) (leaf 86611841 6 [])))) (row 93814587 14 [1,5,9] (row 93359137 15 [] (row 93354073 14 [11] (leaf 92630371 10 [1,5]) (leaf 93355543 12 [])) (row 93389377 16 [] (leaf 93388081 5 [3]) (leaf 93404671 17 [1,3,13]))) (row 105022783 12 [] (row 96468233 11 [] (leaf 96006137 8 [2,8]) (leaf 103605193 6 [])) (row 105024987 4 [] (leaf 105024233 10 [2]) .nil))))
private def rowTree45 : Cache := row 83391669 6 [5] rowTree90 rowTree91
private def rowTree22 : Cache := row 73110447 10 [] rowTree44 rowTree45
private def rowTree92 : Cache := (row 108526779 7 [] (row 108432257 4 [4] (row 107678601 3 [3] (row 107606573 11 [] (leaf 106947583 22 []) (leaf 107673833 9 [4])) (row 107679721 9 [9] (leaf 107679617 11 [4]) (leaf 107679743 5 []))) (row 108513747 4 [] (row 108452417 24 [6] (leaf 108440649 7 [1]) (leaf 108453879 14 [3])) (row 108526463 14 [4,6] (leaf 108526111 14 [5]) (leaf 108526591 13 [5,11])))) (row 119793827 5 [4] (row 109169339 8 [] (row 109099657 9 [] (leaf 108527409 4 [3]) (leaf 109163611 11 [9])) (row 116573409 10 [5] (leaf 110591251 8 [7]) (leaf 119791613 6 [2,6]))) (row 122092263 8 [4] (row 122091903 4 [] (leaf 121008267 11 []) (leaf 122092111 10 [1])) (row 123657811 6 [] (leaf 122738769 9 [9]) (leaf 123787633 6 [3])))))
private def rowTree93 : Cache := (row 145133441 8 [2] (row 130022401 12 [5,7] (row 128958847 15 [5] (row 125398337 15 [] (leaf 125074693 7 []) (leaf 128958721 14 [1,5,13])) (row 129006853 23 [] (leaf 128967613 8 []) (leaf 129891361 22 [13,17]))) (row 144208313 11 [6] (row 133168771 16 [11] (leaf 133152769 17 [5,11]) (leaf 139157657 15 [])) (row 145076417 12 [4,6] (leaf 145076291 14 [6]) (leaf 145115127 9 [])))) (row 146993047 14 [1,9,13] (row 146257659 13 [7,12,13] (row 146120671 17 [11] (leaf 146102139 7 []) (leaf 146242813 10 [7])) (row 146274367 14 [5,13] (leaf 146274047 5 []) (leaf 146275749 3 []))) (row 148157473 12 [] (row 147707477 11 [] (leaf 147093559 5 []) (leaf 147734401 15 [5,13])) (row 148158463 14 [] (leaf 148158391 13 [11]) .nil))))
private def rowTree46 : Cache := row 123788461 8 [] rowTree92 rowTree93
private def rowTree94 : Cache := (row 151895047 12 [] (row 150339583 10 [] (row 149814153 13 [3,11] (row 149685121 12 [1,11] (leaf 148897663 15 []) (leaf 149788817 5 [])) (row 150338437 5 [] (leaf 149814787 16 []) (leaf 150338983 14 []))) (row 150994647 17 [2] (row 150975647 9 [2] (leaf 150862721 9 []) (leaf 150976367 11 [])) (row 151869331 11 [] (leaf 151868251 9 []) (leaf 151887871 15 [1])))) (row 163101753 2 [] (row 153976831 14 [] (row 153064063 14 [3,7,11] (leaf 153047683 6 []) (leaf 153073189 14 [5])) (row 155188027 16 [] (leaf 155170303 13 [7]) (leaf 162273127 9 [1,9]))) (row 165479857 5 [] (row 164523383 12 [6,12] (leaf 164495943 13 [2]) (leaf 165367179 14 [9])) (row 166200191 5 [] (leaf 165479947 10 []) .nil))))
private def rowTree95 : Cache := (row 172197071 10 [2,6] (row 169684831 14 [] (row 166783319 4 [] (row 166780763 12 [6,10] (leaf 166780349 13 []) (leaf 166782883 9 [])) (row 168359201 6 [] (leaf 167488929 9 [1,9]) (leaf 169130047 6 [1]))) (row 170855441 5 [] (row 169868817 7 [4] (leaf 169866999 12 []) (leaf 169869303 10 [])) (row 170874817 5 [] (leaf 170873837 9 [8]) (leaf 170881929 9 [7])))) (row 186809341 11 [7,11] (row 185260741 11 [] (row 174565917 7 [1] (leaf 172206927 6 [5]) (leaf 182991169 6 [])) (row 185322463 9 [] (leaf 185322433 12 [7]) (leaf 186697463 9 []))) (row 192805441 14 [3,5] (row 187628647 6 [] (leaf 186907913 14 [8,12]) (leaf 192169161 8 [])) (row 193756527 6 [] (leaf 193680829 12 [1,5,9]) .nil))))
private def rowTree47 : Cache := row 166678271 16 [] rowTree94 rowTree95
private def rowTree23 : Cache := row 148879403 14 [8,10] rowTree46 rowTree47
private def rowTree11 : Cache := row 105029153 22 [22] rowTree22 rowTree23
private def rowTree5 : Cache := row 43057151 22 [] rowTree10 rowTree11
private def rowTree2 : Cache := row 8125441 16 [] rowTree4 rowTree5
private def rowTree96 : Cache := (row 218338793 9 [4] (row 215966299 8 [7] (row 214279099 5 [] (row 211496891 15 [] (leaf 210060287 10 [4,10]) (leaf 212222641 10 [])) (row 215359407 13 [] (leaf 215357193 10 [10]) (leaf 215359483 7 [7]))) (row 217028529 11 [9] (row 216907749 13 [1,13] (leaf 216881297 8 []) (leaf 217027471 9 [])) (row 217054611 10 [3] (leaf 217052911 14 [1,7,11]) (leaf 217055231 16 [])))) (row 247314817 10 [1] (row 239599359 3 [1] (row 219918913 9 [] (leaf 218350519 8 [1]) (leaf 221191291 13 [])) (row 244184221 12 [] (leaf 243922153 12 []) (leaf 245618127 10 [4,5]))) (row 255311743 10 [7] (row 247576853 7 [2,4] (leaf 247575193 6 []) (leaf 248915809 5 [1])) (row 257950081 10 [] (leaf 257755009 7 []) (leaf 259752001 21 [15])))))
private def rowTree97 : Cache := (row 292551543 13 [8] (row 290157281 9 [2] (row 286235617 11 [] (row 260046847 17 [] (leaf 260045791 18 [5,9,11,17]) (leaf 266305411 13 [1])) (row 288487271 3 [] (leaf 286235623 10 [3]) (leaf 289958671 9 []))) (row 292256801 13 [2] (row 290263199 10 [] (leaf 290200969 5 [1]) (leaf 292253827 11 [1])) (row 292437503 16 [2,4,10,14] (leaf 292417231 9 [7]) (leaf 292475009 8 [4])))) (row 298325413 10 [7] (row 296746159 6 [] (row 292551867 13 [8,9,10] (leaf 292551551 8 [6]) (leaf 293986093 9 [7])) (row 297793241 12 [2] (leaf 297758947 13 [5]) (leaf 297793303 16 [3]))) (row 299593507 7 [] (row 299559347 7 [2] (leaf 298330111 7 []) (leaf 299592873 5 [2,4])) (row 300641317 10 [] (leaf 299628297 11 [8]) .nil))))
private def rowTree48 : Cache := row 259979263 16 [7] rowTree96 rowTree97
private def rowTree98 : Cache := (row 330733367 8 [] (row 306151423 11 [] (row 301989307 14 [] (row 301934583 13 [] (leaf 300677947 7 []) (leaf 301987503 18 [4,14])) (row 303775741 22 [3,7,11,17] (leaf 303720121 10 []) (leaf 303792127 12 []))) (row 324546223 7 [] (row 310339423 10 [] (leaf 306181783 25 []) (leaf 310377607 13 [])) (row 328991877 8 [5,8] (leaf 328771503 9 []) (leaf 328997223 10 [3])))) (row 339442561 11 [1] (row 335617439 4 [] (row 333337783 10 [] (leaf 330975391 9 [3]) (leaf 334977787 15 [5])) (row 338260093 9 [] (leaf 337083273 8 []) (leaf 339369983 5 [2]))) (row 341581567 8 [1] (row 339696657 9 [] (leaf 339695847 14 [10]) (leaf 339737471 11 [10])) (row 341636059 8 [] (leaf 341635969 9 [9]) .nil))))
private def rowTree99 : Cache := (row 373372133 10 [] (row 344413781 5 [] (row 341766071 15 [] (row 341763731 7 [] (leaf 341747383 8 []) (leaf 341765509 12 [])) (row 344284111 13 [3] (leaf 344046631 7 [3]) (leaf 344323517 9 [2,8]))) (row 344457207 10 [2,5] (row 344454911 10 [2,6,10] (leaf 344454751 9 [5]) (leaf 344456559 13 [5])) (row 349131833 10 [2,10] (leaf 346443173 11 [2,4]) (leaf 349174809 5 [3])))) (row 384340571 7 [2] (row 375257263 5 [] (row 373563361 7 [7] (leaf 373561921 9 [7]) (leaf 373719169 7 [])) (row 384337179 11 [] (leaf 382858391 8 [6]) (leaf 384338313 7 [4]))) (row 387361621 10 [7] (row 385875209 10 [] (leaf 385565281 16 [3,7,13]) (leaf 387052461 12 [3,11])) (row 411184217 8 [4] (leaf 387361657 13 [5]) .nil))))
private def rowTree49 : Cache := row 341729441 10 [] rowTree98 rowTree99
private def rowTree24 : Cache := row 300676837 11 [9] rowTree48 rowTree49
private def rowTree100 : Cache := (row 433815497 14 [2,10] (row 424448153 12 [4] (row 420120369 5 [] (row 416837241 5 [] (leaf 416815591 11 []) (leaf 420115621 6 [])) (row 422605013 5 [2] (leaf 420163201 6 []) (leaf 424447081 5 [1]))) (row 430713007 10 [] (row 425955511 5 [] (leaf 425954593 9 []) (leaf 427789183 10 [3])) (row 433733263 16 [7,15] (leaf 430714377 8 [1]) (leaf 433814081 13 [])))) (row 436698263 8 [] (row 434110441 7 [] (row 434104553 10 [] (leaf 434056851 7 [2,3,5]) (leaf 434105821 14 [13])) (row 436404439 11 [1,7] (leaf 434110463 12 [2,8,12]) (leaf 436654321 8 []))) (row 445865947 10 [9] (row 436701037 7 [1,5] (leaf 436700041 7 []) (leaf 445811557 12 [])) (row 488367631 14 [] (leaf 445865983 20 [15]) (leaf 488367639 7 [5])))))
private def rowTree101 : Cache := (row 520029463 7 [] (row 495152503 6 [3] (row 494628163 13 [7,11] (row 490768259 8 [] (leaf 488369043 12 []) (leaf 491287689 5 [])) (row 495151919 9 [] (leaf 494629633 16 [11]) (leaf 495151983 11 []))) (row 519568417 15 [] (row 516026527 11 [1] (leaf 499893539 8 []) (leaf 519503011 10 [7])) (row 519962623 8 [3] (leaf 519825433 9 [7]) (leaf 520022017 6 [5])))) (row 576976601 9 [] (row 536866807 15 [] (row 532610821 19 [5,13,17] (leaf 520092673 9 [3]) (leaf 532672417 13 [])) (row 576906311 4 [] (leaf 572462279 5 []) (leaf 576974471 7 []))) (row 584443241 11 [] (row 580401049 9 [] (leaf 579916417 7 [5]) (leaf 580525119 9 [1])) (row 584507653 8 [] (leaf 584482687 9 [5]) .nil))))
private def rowTree50 : Cache := row 488368511 4 [] rowTree100 rowTree101
private def rowTree102 : Cache := (row 601353637 7 [1] (row 590938111 14 [1,5,7] (row 585103023 5 [] (row 584876291 9 [] (leaf 584875007 9 []) (leaf 585097441 13 [])) (row 588366811 7 [] (leaf 588365473 8 []) (leaf 588374617 8 []))) (row 599185619 8 [] (row 599151447 4 [1] (leaf 593006959 15 []) (leaf 599184603 11 [4,8])) (row 599261183 12 [] (leaf 599260041 7 []) (leaf 601282603 5 [])))) (row 603906047 5 [2,4] (row 603454337 10 [2] (row 601355857 6 [] (leaf 601354783 16 [7]) (leaf 603319813 4 [])) (row 603902587 9 [1] (leaf 603897857 15 [8]) (leaf 603905023 17 []))) (row 607501897 7 [] (row 603975159 10 [] (leaf 603971551 16 []) (leaf 603978587 10 [])) (row 607551487 11 [] (leaf 607551103 11 [7]) .nil))))
private def rowTree103 : Cache := (row 683271811 9 [7] (row 664796359 12 [5] (row 620755771 11 [5,7] (row 615902629 9 [3] (leaf 612366631 15 []) (leaf 620677663 12 [3])) (row 657983771 10 [] (leaf 657571113 15 []) (leaf 661919899 8 []))) (row 678739967 11 [2] (row 667133343 8 [3,4] (leaf 667129277 4 []) (leaf 674131959 5 [])) (row 679477203 11 [] (leaf 679475259 4 [1]) (leaf 683163133 8 [])))) (row 698342107 13 [] (row 688831361 3 [] (row 688565597 11 [2,8] (leaf 683523017 9 [4]) (leaf 688829679 8 [4])) (row 688912461 8 [2,3] (leaf 688840703 11 []) (leaf 698258177 9 [4]))) (row 698351579 9 [] (row 698349247 16 [] (leaf 698346287 6 []) (leaf 698349581 6 [])) (row 741289729 9 [7] (leaf 741045889 8 [3,7]) .nil))))
private def rowTree51 : Cache := row 607576063 10 [3] rowTree102 rowTree103
private def rowTree25 : Cache := row 584515287 17 [2,4,6,12] rowTree50 rowTree51
private def rowTree12 : Cache := row 414421817 16 [] rowTree24 rowTree25
private def rowTree104 : Cache := (row 771129091 16 [7] (row 765202303 24 [3,11] (row 747237367 6 [] (row 747122371 11 [] (leaf 747035551 9 [9]) (leaf 747126691 11 [1])) (row 750512781 10 [2,5,9] (leaf 747631721 11 [2]) (leaf 750514517 8 []))) (row 768604009 8 [5] (row 765716759 8 [4] (leaf 765626231 7 [2]) (leaf 768558519 5 [])) (row 768676617 5 [] (leaf 768672199 10 [7]) (leaf 768972681 4 [])))) (row 840280801 10 [3] (row 771745841 13 [2] (row 771610601 13 [] (leaf 771226177 16 []) (leaf 771649537 8 [])) (row 840186657 9 [6] (leaf 774104913 6 []) (leaf 840232233 11 [2,7,11]))) (row 855476231 11 [] (row 840900539 6 [] (leaf 840282271 8 [1]) (leaf 848894161 6 [])) (row 855580601 11 [] (leaf 855578623 11 []) (leaf 857105443 6 [])))))
private def rowTree105 : Cache := (row 891623077 7 [] (row 868211711 10 [] (row 863930659 7 [5] (row 861435031 7 [] (leaf 861429697 10 []) (leaf 863863873 7 [])) (row 868106753 7 [] (leaf 867631031 12 []) (leaf 868113679 10 [7]))) (row 879681463 24 [7,19] (row 873393097 5 [] (leaf 868214097 6 [6]) (leaf 879574153 7 [7])) (row 880273663 5 [3] (leaf 880185343 13 [3]) (leaf 880279529 10 [])))) (row 990303911 5 [] (row 976738167 5 [1,2] (row 976734999 11 [1] (leaf 891731857 9 [1]) (leaf 976735273 11 [])) (row 989262451 13 [] (leaf 989134067 9 [8]) (leaf 989640257 14 []))) (row 1032052927 7 [1] (row 1031724523 7 [3] (leaf 1031669641 14 [1,3,7]) (leaf 1031931007 2 [])) (row 1032056737 13 [1] (leaf 1032053023 5 []) .nil))))
private def rowTree52 : Cache := row 861428681 8 [] rowTree104 rowTree105
private def rowTree106 : Cache := (row 1177037119 6 [] (row 1153949053 7 [3] (row 1073602561 13 [1] (row 1039786243 6 [] (leaf 1039135843 15 []) (leaf 1040179177 4 [])) (row 1104555449 8 [8] (leaf 1073733343 18 [15]) (leaf 1153948871 7 []))) (row 1169022249 6 [] (row 1161050237 8 [] (leaf 1160902591 5 []) (leaf 1168936453 12 [])) (row 1169750011 9 [1,5] (leaf 1169027203 8 []) (leaf 1176749107 6 [])))) (row 1191179993 13 [10] (row 1185050683 8 [7] (row 1181867207 8 [6] (leaf 1181723761 6 []) (leaf 1181876221 11 [11])) (row 1191172963 16 [] (leaf 1191032383 14 []) (leaf 1191178927 9 []))) (row 1198369079 8 [] (row 1193320411 5 [] (leaf 1193315749 3 [1,3]) (leaf 1197481951 8 [])) (row 1198513223 8 [] (leaf 1198374921 4 []) .nil))))
private def rowTree107 : Cache := (row 1298075617 8 [5] (row 1224579073 10 [3] (row 1207721987 7 [] (row 1202711899 9 [9] (leaf 1202568709 9 [7]) (leaf 1202713231 11 [1,9,11])) (row 1207956031 13 [] (leaf 1207805173 14 [11]) (leaf 1215159241 14 [9]))) (row 1231659589 9 [7] (row 1224734359 15 [] (leaf 1224596353 11 []) (leaf 1224734431 11 [])) (row 1231805221 5 [1] (leaf 1231764607 7 []) (leaf 1241504179 8 [])))) (row 1342469629 7 [] (row 1334244871 15 [] (row 1323828061 9 [] (leaf 1322936441 5 [2]) (leaf 1329592591 8 [])) (row 1340061881 15 [14] (leaf 1334244943 7 []) (leaf 1340080057 6 [1]))) (row 1366972307 9 [2] (row 1348245649 9 [] (leaf 1346874497 10 [4]) (leaf 1348333083 9 [])) (row 1367054797 9 [5,9] (leaf 1366990839 9 [9]) .nil))))
private def rowTree53 : Cache := row 1198518939 12 [3] rowTree106 rowTree107
private def rowTree26 : Cache := row 1039010977 11 [] rowTree52 rowTree53
private def rowTree108 : Cache := (row 1493761289 8 [] (row 1377824849 8 [] (row 1377301949 4 [4] (row 1377294031 12 [] (leaf 1377131123 7 [2]) (leaf 1377296383 14 [])) (row 1377810103 9 [3] (leaf 1377658701 11 [11]) (leaf 1377819647 8 [2]))) (row 1396524559 13 [] (row 1377828827 19 [2,6,14] (leaf 1377828791 9 [6]) (leaf 1385772691 10 [3])) (row 1462058659 7 [] (leaf 1396686847 15 []) (leaf 1493687233 7 [7])))) (row 1537344271 5 [1,5] (row 1530218047 11 [] (row 1494253381 7 [] (leaf 1493762047 9 [1]) (leaf 1495263281 9 [])) (row 1531428991 9 [1] (leaf 1530404737 13 [1,5,13]) (leaf 1531442327 7 [4]))) (row 1543204867 7 [] (row 1542443527 15 [] (leaf 1542265537 13 []) (leaf 1542450883 12 [])) (row 1543492073 7 [6] (leaf 1543221247 9 [1]) (leaf 1549275877 6 [])))))
private def rowTree109 : Cache := (row 1759148233 15 [] (row 1722875513 9 [] (row 1711159873 10 [3] (row 1680564541 8 [] (leaf 1680459511 9 []) (leaf 1682171217 7 [1,2])) (row 1722763409 8 [] (leaf 1711161131 11 []) (leaf 1722873871 7 [3,7]))) (row 1736436887 6 [2,6] (row 1736227403 5 [2] (leaf 1735248969 5 [4]) (leaf 1736423407 8 [])) (row 1746691987 5 [] (leaf 1745431231 7 [1]) (leaf 1746786121 8 [5])))) (row 1965154671 5 [] (row 1783463713 12 [] (row 1760559103 5 [] (leaf 1759362853 15 [15]) (leaf 1777393663 11 [])) (row 1953476199 4 [4] (leaf 1911685093 4 []) (leaf 1963068337 5 []))) (row 2061663517 4 [] (row 1980625289 6 [] (leaf 1978268111 9 []) (leaf 2006623357 7 [])) (row 2063858077 9 [5] (leaf 2063339281 10 [5]) .nil))))
private def rowTree54 : Cache := row 1680371843 7 [] rowTree108 rowTree109
private def rowTree110 : Cache := (row 2307906617 9 [] (row 2080358881 6 [] (row 2078020963 14 [] (row 2064113347 11 [] (leaf 2064105853 6 []) (leaf 2064113473 8 [])) (row 2079833983 7 [] (leaf 2079453283 6 []) (leaf 2080112641 3 [3]))) (row 2147074051 5 [1] (row 2130434143 10 [] (leaf 2080366303 9 [7]) (leaf 2130702241 13 [])) (row 2147477503 17 [15] (leaf 2147205121 12 [7]) (leaf 2147483647 22 [])))) (row 2353650163 6 [] (row 2339500021 11 [3] (row 2321220529 8 [] (leaf 2307909173 5 []) (leaf 2338061147 11 [10])) (row 2340412119 10 [] (leaf 2339528963 9 []) (leaf 2351887777 9 []))) (row 2372664193 11 [] (row 2363734343 5 [] (leaf 2363454887 6 [4]) (leaf 2370535423 7 [])) (row 2382346423 10 [] (leaf 2382345857 11 [4]) .nil))))
private def rowTree111 : Cache := (row 2449008643 8 [] (row 2405137381 10 [1,7] (row 2397012097 12 [] (row 2396895377 9 [] (leaf 2396748699 9 []) (leaf 2396913151 10 [])) (row 2397044191 11 [1,7] (leaf 2397037751 6 []) (leaf 2397044609 11 [4]))) (row 2430187411 7 [] (row 2405426461 10 [] (leaf 2405137387 8 []) (leaf 2415616001 10 [10])) (row 2430205951 10 [1] (leaf 2430205927 11 []) (leaf 2430318409 8 [])))) (row 2666702191 8 [7] (row 2463319051 6 [] (row 2449454191 9 [1] (leaf 2449165183 14 []) (leaf 2463314479 4 [])) (row 2483008987 9 [] (leaf 2463624613 5 []) (leaf 2666685011 6 []))) (row 2714959867 11 [] (row 2668525291 7 [7] (leaf 2668489669 9 []) (leaf 2680123903 8 [])) (row 2733639767 4 [] (leaf 2732755139 6 []) .nil))))
private def rowTree55 : Cache := row 2386626799 4 [] rowTree110 rowTree111
private def rowTree27 : Cache := row 2064105727 10 [] rowTree54 rowTree55
private def rowTree13 : Cache := row 1377128567 4 [] rowTree26 rowTree27
private def rowTree6 : Cache := row 741691711 6 [] rowTree12 rowTree13
private def rowTree112 : Cache := (row 3062881733 9 [] (row 2987501303 6 [] (row 2734129143 4 [2] (row 2733981669 10 [1,3] (leaf 2733961361 6 [6]) (leaf 2734119881 13 [10])) (row 2793406279 9 [1,9] (leaf 2754601271 9 []) (leaf 2964183073 17 [3,7]))) (row 3060249277 7 [] (row 2988506623 9 [] (leaf 2987524093 11 []) (leaf 3002066783 5 [])) (row 3060809347 10 [] (leaf 3060435967 13 [13]) (leaf 3060809473 11 [7])))) (row 3360798113 8 [8] (row 3086984191 13 [] (row 3084529603 8 [] (leaf 3084522247 10 []) (leaf 3086983363 7 [7])) (row 3315375073 6 [] (leaf 3096419687 6 []) (leaf 3360775433 5 [4]))) (row 3395576521 4 [] (row 3364342433 4 [] (leaf 3362024927 6 []) (leaf 3380840081 10 [6])) (row 3407635753 9 [] (leaf 3407621879 5 []) (leaf 3428425783 6 [])))))
private def rowTree113 : Cache := (row 4128227329 8 [] (row 3927586181 7 [2] (row 3520668163 5 [] (row 3472418821 4 [3] (leaf 3455406949 9 []) (leaf 3493421033 6 [])) (row 3902751113 8 [6] (leaf 3554136427 9 []) (leaf 3906952389 7 []))) (row 3958141793 6 [] (row 3957059137 5 [] (leaf 3927640481 10 []) (leaf 3957060571 14 [])) (row 3961215571 8 [1] (leaf 3960834047 4 []) (leaf 4012739429 9 [])))) (row 4261379209 10 [1] (row 4159168771 8 [3,7] (row 4128235711 5 [] (leaf 4128231901 6 []) (leaf 4156522561 13 [3])) (row 4260632449 6 [] (leaf 4160716831 9 []) (leaf 4260888607 11 []))) (row 4615263623 8 [] (row 4294434817 8 [] (leaf 4261412863 19 []) (leaf 4451653467 5 [])) (row 4615827553 5 [] (leaf 4615812737 8 []) .nil))))
private def rowTree56 : Cache := row 3442012927 7 [1] rowTree112 rowTree113
private def rowTree114 : Cache := (row 4793223857 5 [] (row 4726639193 10 [] (row 4675535027 5 [] (row 4642440931 4 [] (leaf 4639337761 4 []) (leaf 4644238743 8 [6,8])) (row 4680779743 9 [7] (leaf 4676115753 12 []) (leaf 4703774563 5 []))) (row 4741068439 6 [3] (row 4727468701 4 [] (leaf 4726900757 8 [2,4,8]) (leaf 4727495879 9 [])) (row 4773253561 11 [] (leaf 4764692921 13 []) (leaf 4773281761 5 [])))) (row 4830937091 6 [2] (row 4794080201 3 [2] (row 4793497389 7 [] (leaf 4793497271 10 []) (leaf 4793827327 8 [1])) (row 4810274761 7 [] (leaf 4794088381 8 []) (leaf 4826581519 13 []))) (row 4860411901 13 [] (row 4831801263 9 [6] (leaf 4831800047 7 [2]) (leaf 4859800051 5 [5])) (row 4860664777 6 [] (leaf 4860608503 8 []) .nil))))
private def rowTree115 : Cache := (row 5461740283 6 [3] (row 4927244527 6 [] (row 4898909623 7 [] (row 4898413441 9 [] (leaf 4898342047 10 []) (leaf 4898908381 7 [5])) (row 4925852023 11 [] (leaf 4898937727 7 []) (leaf 4926652453 7 []))) (row 5259989169 8 [4] (row 4966041727 8 [] (leaf 4965421303 6 []) (leaf 5192271923 4 [])) (row 5337011233 6 [] (leaf 5260568877 4 []) (leaf 5429919743 7 [])))) (row 5510634497 10 [2] (row 5468257063 8 [] (row 5467959223 8 [] (leaf 5466172837 6 []) (leaf 5467963337 7 [2])) (row 5508540467 13 [4,8] (leaf 5468258177 7 [2]) (leaf 5509213531 9 []))) (row 5586747391 10 [] (row 5511304871 6 [] (leaf 5510725631 7 []) (leaf 5511315091 7 [])) (row 5977899007 12 [5] (leaf 5586812557 14 []) .nil))))
private def rowTree57 : Cache := row 4860673921 9 [9] rowTree114 rowTree115
private def rowTree28 : Cache := row 4639331209 6 [] rowTree56 rowTree57
private def rowTree116 : Cache := (row 6940954687 11 [] (row 6724140219 8 [3] (row 6631762363 6 [] (row 6169772641 8 [3] (leaf 6125778943 11 []) (leaf 6169774111 10 [5])) (row 6721856873 9 [8] (leaf 6721838021 7 []) (leaf 6722597977 6 []))) (row 6856930021 5 [] (row 6814954639 5 [1] (leaf 6814847329 6 []) (leaf 6856837843 6 [])) (row 6891429829 5 [] (leaf 6886820417 4 []) (leaf 6940173587 4 [])))) (row 7700121607 17 [] (row 7040930563 5 [] (row 6945692671 11 [] (leaf 6945673087 8 []) (leaf 6945712569 6 [5])) (row 7041482743 6 [] (leaf 7041482729 7 []) (leaf 7133801317 8 []))) (row 7922431799 8 [] (row 7917133167 6 [] (leaf 7859779937 4 []) (leaf 7921668087 9 [])) (row 8255471551 6 [1] (leaf 8255415229 4 []) (leaf 8256453769 9 [])))))
private def rowTree117 : Cache := (row 9288510633 9 [8] (row 8522760703 10 [] (row 8320475263 7 [] (row 8318158873 7 [] (leaf 8317330051 7 []) (leaf 8318329609 6 [])) (row 8321465311 10 [1,3] (leaf 8321304577 7 []) (leaf 8522760577 9 []))) (row 8902206603 6 [2] (row 8588861443 7 [] (leaf 8588345347 6 []) (leaf 8588877823 10 [])) (row 9231592393 9 [] (leaf 9159486563 17 [8,10]) (leaf 9279298879 3 [])))) (row 9586953521 7 [] (row 9454982741 6 [] (row 9407554081 7 [] (leaf 9352222587 10 [1,5]) (leaf 9413992729 8 [])) (row 9528287233 6 [] (leaf 9528286303 7 []) (leaf 9586429427 6 []))) (row 9620522113 5 [] (row 9588160529 8 [4] (leaf 9587636369 5 []) (leaf 9588178309 5 [])) (row 9621705817 6 [] (leaf 9621694267 8 [5]) .nil))))
private def rowTree58 : Cache := row 8317329793 5 [] rowTree116 rowTree117
private def rowTree118 : Cache := (row 10720556667 10 [4,10] (row 9796817539 12 [5] (row 9663471617 10 [6] (row 9662459647 8 [] (leaf 9662441471 6 [2,6]) (leaf 9662459903 5 [4])) (row 9720805267 4 [] (leaf 9663600087 9 []) (leaf 9721320283 5 []))) (row 10590578441 6 [] (row 10385480057 5 [2] (leaf 9853304779 9 [1]) (leaf 10520428077 7 [])) (row 10666808983 5 [] (leaf 10590624361 7 []) (leaf 10719291447 11 [5,6])))) (row 11173474303 12 [7] (row 10936479451 6 [] (row 10932345547 8 [] (leaf 10923480439 5 []) (leaf 10932355001 7 [])) (row 11017091513 4 [2] (leaf 11017081039 4 [3]) (leaf 11018352211 6 []))) (row 11947859113 8 [] (row 11860450879 9 [3,5] (leaf 11855967271 4 []) (leaf 11914452549 6 [])) (row 11949496393 8 [] (leaf 11948569253 6 []) .nil))))
private def rowTree119 : Cache := (row 13880322167 5 [4] (row 13443675097 7 [] (row 12395573023 8 [] (row 12346452991 6 [5] (leaf 12008203839 7 [7]) (leaf 12347805697 7 [])) (row 13263463211 5 [2] (leaf 12395667447 8 [6]) (leaf 13337893441 5 []))) (row 13689186311 4 [] (row 13582341697 5 [] (leaf 13443714737 7 [2]) (leaf 13582343041 6 [])) (row 13773456959 7 [] (leaf 13689278983 13 []) (leaf 13773642633 6 [4,6])))) (row 15925588799 8 [] (row 14265915397 6 [1] (row 13891297793 16 [] (leaf 13882057947 4 [1]) (leaf 13891346431 13 [])) (row 15704581661 7 [2] (leaf 15611019241 7 []) (leaf 15843336169 6 []))) (row 16642867327 11 [] (row 16624183297 6 [] (leaf 16512844927 5 []) (leaf 16626188353 15 [3,7])) (row 16642930621 11 [] (leaf 16642871017 5 []) .nil))))
private def rowTree59 : Cache := row 11953980001 4 [] rowTree118 rowTree119
private def rowTree29 : Cache := row 9621733339 12 [7] rowTree58 rowTree59
private def rowTree14 : Cache := row 6121618423 15 [] rowTree28 rowTree29
private def rowTree120 : Cache := (row 18910003201 8 [] (row 18702188667 10 [10] (row 18463326137 3 [] (row 18382445567 8 [2] (leaf 17176674313 4 []) (leaf 18463251161 8 [])) (row 18574722693 6 [3] (leaf 18557325217 10 []) (leaf 18577021257 5 []))) (row 18723045377 5 [] (row 18704497697 7 [] (leaf 18704244001 5 [1]) (leaf 18715936793 6 [])) (row 18907684181 6 [] (leaf 18723118081 5 []) (leaf 18909744241 5 [])))) (row 19327297527 10 [2,6,8] (row 19175254451 7 [] (row 19172950289 6 [] (leaf 18910019551 10 [3]) (leaf 19173907287 7 [])) (row 19324657697 10 [] (leaf 19307023363 4 []) (leaf 19324915711 6 [1]))) (row 19440295003 4 [] (row 19327352823 10 [] (leaf 19327351807 13 []) (leaf 19439255827 13 [])) (row 19595507713 3 [] (leaf 19441591993 5 []) (leaf 19708879429 5 [1])))))
private def rowTree121 : Cache := (row 23907958531 8 [] (row 21871853343 5 [] (row 21347937719 6 [] (row 19864184671 16 [9] (leaf 19864071859 4 []) (leaf 21181197263 5 [4])) (row 21742903297 4 [] (leaf 21648605317 7 []) (leaf 21864710107 7 [1]))) (row 22346947387 7 [] (row 22344176417 4 [4] (leaf 22036574017 5 []) (leaf 22344220709 10 [])) (row 23737304951 6 [2] (leaf 23721271393 8 []) (leaf 23907870271 4 [1])))) (row 27547284123 5 [] (row 24695866889 7 [] (row 24486477823 9 [] (leaf 24486291007 5 []) (leaf 24679236193 10 [])) (row 26885948017 7 [1] (leaf 26677647657 9 [4]) (leaf 27375134951 10 [2]))) (row 27764193857 5 [] (row 27763817281 6 [5] (leaf 27547285257 7 []) (leaf 27764114423 5 [])) (row 28312485211 7 [] (leaf 27779310113 15 [10]) .nil))))
private def rowTree60 : Cache := row 19861779967 6 [1] rowTree120 rowTree121
private def rowTree122 : Cache := (row 37405961893 10 [] (row 33285611521 5 [5] (row 33025949569 7 [] (row 31656484793 8 [2] (leaf 30978113431 5 []) (leaf 33025815457 5 [])) (row 33273151843 4 [] (leaf 33252179497 5 []) (leaf 33281218627 8 []))) (row 34355273761 7 [] (row 33285865471 10 [] (leaf 33285860863 9 [3]) (leaf 34355150881 14 [])) (row 37139562881 9 [] (leaf 36637764721 4 []) (leaf 37404376343 4 [])))) (row 38352715767 6 [1] (row 37815016081 5 [1] (row 37432000351 15 [5,11] (leaf 37408703049 9 [5,9]) (leaf 37630201747 3 [])) (row 38117543297 8 [2] (leaf 37928565793 6 []) (leaf 38352412881 3 [1]))) (row 38878493113 6 [] (row 38654107649 9 [4] (leaf 38649241667 5 []) (leaf 38654279681 9 [2])) (row 39191276911 7 [] (leaf 38880589933 4 []) .nil))))
private def rowTree123 : Cache := (row 49392123881 7 [] (row 44073708031 8 [7] (row 43729420177 5 [] (row 42881980121 5 [] (leaf 42876747847 8 [1]) (leaf 43439233671 7 [])) (row 44068114073 6 [2] (leaf 43743707109 9 [9]) (leaf 44073016963 5 []))) (row 47474609879 4 [] (row 44090079233 3 [] (leaf 44089923223 10 [7]) (leaf 44332668207 7 [])) (row 49358179657 7 [] (leaf 47815924417 9 []) (leaf 49391982569 6 [])))) (row 56299616833 6 [] (row 54757058567 5 [2] (row 53801091063 8 [] (leaf 53771894563 4 []) (leaf 54329363513 5 [])) (row 55521531383 6 [4,6] (leaf 55094388287 6 []) (leaf 55558758473 4 []))) (row 62444076941 6 [] (row 57063824869 4 [] (leaf 56624979841 4 []) (leaf 57070410499 9 [])) (row 62817776701 6 [] (leaf 62511234039 8 [3]) .nil))))
private def rowTree61 : Cache := row 39728133691 8 [] rowTree122 rowTree123
private def rowTree30 : Cache := row 28535368549 6 [] rowTree60 rowTree61
private def rowTree124 : Cache := (row 73852078081 6 [] (row 66571722487 9 [9] (row 66538630153 5 [3] (row 66043458433 5 [] (leaf 63337069121 5 []) (leaf 66504375841 5 [])) (row 66563350561 7 [] (leaf 66562754689 10 [5]) (leaf 66571091971 8 [7]))) (row 68706353251 3 [] (row 66571993057 6 [] (leaf 66571802593 6 [3]) (leaf 68182084489 8 [])) (row 68718821377 7 [] (leaf 68710170691 9 []) (leaf 68718952447 10 [])))) (row 76225781831 7 [] (row 75630032161 7 [1] (row 74817989797 12 [] (leaf 73852739113 5 []) (leaf 75311883793 8 [])) (row 75640078207 9 [] (leaf 75639554047 7 []) (leaf 75925244833 9 []))) (row 77299900407 4 [] (row 76705415167 9 [1] (leaf 76704386977 8 []) (leaf 77298851969 7 [])) (row 77309190107 12 [] (leaf 77308141571 6 [6]) (leaf 77765978611 5 [1])))))
private def rowTree125 : Cache := (row 98705080321 4 [1] (row 85753495693 14 [3] (row 79446589477 7 [1] (row 78822934903 7 [] (leaf 78382534039 4 []) (leaf 78826063201 5 [5])) (row 79456894939 9 [3] (leaf 79456667611 9 []) (leaf 85391750803 3 []))) (row 97933394557 6 [] (row 88146817651 5 [] (leaf 87482769281 4 []) (leaf 88164900287 12 [12])) (row 98011721807 4 [4] (leaf 97945724479 7 [7]) (leaf 98012495849 6 [])))) (row 137420996737 3 [] (row 114127648267 5 [] (row 111056773957 4 [] (leaf 98716384321 8 []) (leaf 111783538561 6 [1,3])) (row 133143444991 9 [] (leaf 126625939171 11 []) (leaf 136364134561 6 []))) (row 137437872127 11 [] (row 137422045183 9 [3] (leaf 137421905953 13 []) (leaf 137437511683 4 [3])) (row 151280156407 9 [] (leaf 149727862783 10 []) .nil))))
private def rowTree62 : Cache := row 78382479361 8 [] rowTree124 rowTree125
private def rowTree126 : Cache := (row 223439091529 4 [1] (row 176270883913 3 [] (row 154597630211 5 [] (row 153410830333 10 [3] (leaf 152471338937 13 []) (leaf 154449830701 8 [5])) (row 156766306231 8 [1] (leaf 154618003457 4 []) (leaf 157672275931 8 []))) (row 195867723199 6 [1,5] (row 189769080763 13 [3,7] (leaf 176293638077 3 []) (leaf 191292768223 6 [])) (row 219028462273 4 [3] (leaf 197541998851 4 [1]) (leaf 220525050881 6 [])))) (row 274842517603 5 [] (row 272729642881 5 [] (row 256815323419 5 [] (leaf 225326803397 4 []) (leaf 266286891007 4 [])) (row 274842255427 8 [] (leaf 272730423169 6 []) (leaf 274842255487 10 []))) (row 309231018017 5 [] (row 306821656447 13 [5,9] (leaf 302560313273 7 []) (leaf 306821660671 8 [])) (row 313496582281 7 [] (leaf 313494331393 5 []) .nil))))
private def rowTree127 : Cache := (row 1568196418561 4 [] (row 549687132289 8 [1] (row 352585816969 4 [] (row 336653657037 4 [1] (leaf 315293600119 6 []) (leaf 347886968841 6 [2])) (row 532573779967 12 [5] (leaf 430175566913 5 []) (leaf 549686607871 14 [13]))) (row 1099376361463 8 [3] (row 894268308487 8 [1] (leaf 605111671441 6 []) (leaf 1065147564031 8 [])) (row 1231581867391 6 [1] (leaf 1204166437363 7 []) (leaf 1410357111641 10 [])))) (row 9895528497157 7 [] (row 3158948444737 9 [] (row 2199001759777 6 [] (leaf 1778096185889 9 []) (leaf 2199002152993 9 [])) (row 7884924451841 5 [2] (leaf 4397484213313 7 []) (leaf 8001448045061 7 []))) (row 32195064358403 5 [] (row 17025120468991 6 [] (leaf 12635768111107 3 []) (leaf 19788716572837 5 [])) (row 50542773280801 8 [] (leaf 40127122374583 8 []) .nil))))
private def rowTree63 : Cache := row 313532612461 9 [1] rowTree126 rowTree127
private def rowTree31 : Cache := row 152470902713 8 [2,8] rowTree62 rowTree63
private def rowTree15 : Cache := row 63312915301 4 [] rowTree30 rowTree31
private def rowTree7 : Cache := row 17043546271 6 [] rowTree14 rowTree15
private def rowTree3 : Cache := row 2733836543 4 [] rowTree6 rowTree7
private def rowTree1 : Cache := row 208404587 6 [6] rowTree2 rowTree3

def table : Cache := rowTree1

def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_row {d k : Nat} {es : List Nat} {l r : Cache}
    (ok : (0 < d && es.map (fun j => 2^j*d-1) ==
      scan 0 (2^(k+1)*d-2) (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) : validate (row d k es l r) = true := by
  simp only [row, validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid64 : validate rowTree64 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid65 : validate rowTree65 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid32 : validate rowTree32 = true :=
  checked_row (by decide +kernel) valid64 valid65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid66 : validate rowTree66 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid67 : validate rowTree67 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid33 : validate rowTree33 = true :=
  checked_row (by decide +kernel) valid66 valid67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid16 : validate rowTree16 = true :=
  checked_row (by decide +kernel) valid32 valid33
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid68 : validate rowTree68 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid69 : validate rowTree69 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid34 : validate rowTree34 = true :=
  checked_row (by decide +kernel) valid68 valid69
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid70 : validate rowTree70 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid71 : validate rowTree71 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid35 : validate rowTree35 = true :=
  checked_row (by decide +kernel) valid70 valid71
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid17 : validate rowTree17 = true :=
  checked_row (by decide +kernel) valid34 valid35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid8 : validate rowTree8 = true :=
  checked_row (by decide +kernel) valid16 valid17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid72 : validate rowTree72 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid73 : validate rowTree73 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid36 : validate rowTree36 = true :=
  checked_row (by decide +kernel) valid72 valid73
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid74 : validate rowTree74 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid75 : validate rowTree75 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid37 : validate rowTree37 = true :=
  checked_row (by decide +kernel) valid74 valid75
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid18 : validate rowTree18 = true :=
  checked_row (by decide +kernel) valid36 valid37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid76 : validate rowTree76 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid77 : validate rowTree77 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid38 : validate rowTree38 = true :=
  checked_row (by decide +kernel) valid76 valid77
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid78 : validate rowTree78 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid79 : validate rowTree79 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid39 : validate rowTree39 = true :=
  checked_row (by decide +kernel) valid78 valid79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid19 : validate rowTree19 = true :=
  checked_row (by decide +kernel) valid38 valid39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid9 : validate rowTree9 = true :=
  checked_row (by decide +kernel) valid18 valid19
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid4 : validate rowTree4 = true :=
  checked_row (by decide +kernel) valid8 valid9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid80 : validate rowTree80 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid81 : validate rowTree81 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid40 : validate rowTree40 = true :=
  checked_row (by decide +kernel) valid80 valid81
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid82 : validate rowTree82 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid83 : validate rowTree83 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid41 : validate rowTree41 = true :=
  checked_row (by decide +kernel) valid82 valid83
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid20 : validate rowTree20 = true :=
  checked_row (by decide +kernel) valid40 valid41
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid84 : validate rowTree84 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid85 : validate rowTree85 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid42 : validate rowTree42 = true :=
  checked_row (by decide +kernel) valid84 valid85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid86 : validate rowTree86 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid87 : validate rowTree87 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid43 : validate rowTree43 = true :=
  checked_row (by decide +kernel) valid86 valid87
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid21 : validate rowTree21 = true :=
  checked_row (by decide +kernel) valid42 valid43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid10 : validate rowTree10 = true :=
  checked_row (by decide +kernel) valid20 valid21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid88 : validate rowTree88 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid89 : validate rowTree89 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid44 : validate rowTree44 = true :=
  checked_row (by decide +kernel) valid88 valid89
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid90 : validate rowTree90 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid91 : validate rowTree91 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid45 : validate rowTree45 = true :=
  checked_row (by decide +kernel) valid90 valid91
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid22 : validate rowTree22 = true :=
  checked_row (by decide +kernel) valid44 valid45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid92 : validate rowTree92 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid93 : validate rowTree93 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid46 : validate rowTree46 = true :=
  checked_row (by decide +kernel) valid92 valid93
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid94 : validate rowTree94 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid95 : validate rowTree95 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid47 : validate rowTree47 = true :=
  checked_row (by decide +kernel) valid94 valid95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid23 : validate rowTree23 = true :=
  checked_row (by decide +kernel) valid46 valid47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid11 : validate rowTree11 = true :=
  checked_row (by decide +kernel) valid22 valid23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid5 : validate rowTree5 = true :=
  checked_row (by decide +kernel) valid10 valid11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid2 : validate rowTree2 = true :=
  checked_row (by decide +kernel) valid4 valid5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid96 : validate rowTree96 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid97 : validate rowTree97 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid48 : validate rowTree48 = true :=
  checked_row (by decide +kernel) valid96 valid97
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid98 : validate rowTree98 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid99 : validate rowTree99 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid49 : validate rowTree49 = true :=
  checked_row (by decide +kernel) valid98 valid99
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid24 : validate rowTree24 = true :=
  checked_row (by decide +kernel) valid48 valid49
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid100 : validate rowTree100 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid101 : validate rowTree101 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid50 : validate rowTree50 = true :=
  checked_row (by decide +kernel) valid100 valid101
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid102 : validate rowTree102 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid103 : validate rowTree103 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid51 : validate rowTree51 = true :=
  checked_row (by decide +kernel) valid102 valid103
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid25 : validate rowTree25 = true :=
  checked_row (by decide +kernel) valid50 valid51
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid12 : validate rowTree12 = true :=
  checked_row (by decide +kernel) valid24 valid25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid104 : validate rowTree104 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid105 : validate rowTree105 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid52 : validate rowTree52 = true :=
  checked_row (by decide +kernel) valid104 valid105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid106 : validate rowTree106 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid107 : validate rowTree107 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid53 : validate rowTree53 = true :=
  checked_row (by decide +kernel) valid106 valid107
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid26 : validate rowTree26 = true :=
  checked_row (by decide +kernel) valid52 valid53
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid108 : validate rowTree108 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid109 : validate rowTree109 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid54 : validate rowTree54 = true :=
  checked_row (by decide +kernel) valid108 valid109
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid110 : validate rowTree110 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid111 : validate rowTree111 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid55 : validate rowTree55 = true :=
  checked_row (by decide +kernel) valid110 valid111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid27 : validate rowTree27 = true :=
  checked_row (by decide +kernel) valid54 valid55
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid13 : validate rowTree13 = true :=
  checked_row (by decide +kernel) valid26 valid27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid6 : validate rowTree6 = true :=
  checked_row (by decide +kernel) valid12 valid13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid112 : validate rowTree112 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid113 : validate rowTree113 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid56 : validate rowTree56 = true :=
  checked_row (by decide +kernel) valid112 valid113
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid114 : validate rowTree114 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid115 : validate rowTree115 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid57 : validate rowTree57 = true :=
  checked_row (by decide +kernel) valid114 valid115
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid28 : validate rowTree28 = true :=
  checked_row (by decide +kernel) valid56 valid57
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid116 : validate rowTree116 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid117 : validate rowTree117 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid58 : validate rowTree58 = true :=
  checked_row (by decide +kernel) valid116 valid117
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid118 : validate rowTree118 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid119 : validate rowTree119 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid59 : validate rowTree59 = true :=
  checked_row (by decide +kernel) valid118 valid119
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid29 : validate rowTree29 = true :=
  checked_row (by decide +kernel) valid58 valid59
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid14 : validate rowTree14 = true :=
  checked_row (by decide +kernel) valid28 valid29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid120 : validate rowTree120 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid121 : validate rowTree121 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid60 : validate rowTree60 = true :=
  checked_row (by decide +kernel) valid120 valid121
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid122 : validate rowTree122 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid123 : validate rowTree123 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid61 : validate rowTree61 = true :=
  checked_row (by decide +kernel) valid122 valid123
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid30 : validate rowTree30 = true :=
  checked_row (by decide +kernel) valid60 valid61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid124 : validate rowTree124 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid125 : validate rowTree125 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid62 : validate rowTree62 = true :=
  checked_row (by decide +kernel) valid124 valid125
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid126 : validate rowTree126 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid127 : validate rowTree127 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid63 : validate rowTree63 = true :=
  checked_row (by decide +kernel) valid126 valid127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid31 : validate rowTree31 = true :=
  checked_row (by decide +kernel) valid62 valid63
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid15 : validate rowTree15 = true :=
  checked_row (by decide +kernel) valid30 valid31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid7 : validate rowTree7 = true :=
  checked_row (by decide +kernel) valid14 valid15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid3 : validate rowTree3 = true :=
  checked_row (by decide +kernel) valid6 valid7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid1 : validate rowTree1 = true :=
  checked_row (by decide +kernel) valid2 valid3

theorem all_checked : validate table = true := valid1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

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

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound from PR #43647, using the Graham path inequality from PR #42675.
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

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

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
  · rw [choices_eq_reference]
    apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter] at hp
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
  simpa only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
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
    Realizes present a s S → 262≤a →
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

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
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

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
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
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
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
  rw [choices_eq_reference] at h
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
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
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies the Graham path bound used in PR #42675 to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes true a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · exact Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed)) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes true a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes true a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes true a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes true a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenRapid

namespace OMA.ElevenRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices true s (floor s) C)).all (fun p=>run scale k (after s p))

end OMA.ElevenRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

private theorem no_prune {a s S x xs scan} (r : Realizes true a s S)
    (ha : 262  ≤  a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p  ≤  scan) : cut s x scan xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=prices s (x::xs) scan
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P yesParts.2
  change W   ≤   (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W   ≤   v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold   ≤   N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)   ≤   N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _   ≤   (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _   ≤   (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)  ≤  2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem mem_keep {a s S hi scan p} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p  ≤  q) (hiP : p  ≤  hi) (wide : hi  ≤  scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x  ≤  p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

theorem run_sound {a s S} (ha : 262  ≤  a) (scale fuel : ℕ)
    (r : Realizes true a s S) : run scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi  ≤  scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  scan+1)
      then false else (keep s hi scan (ElevenCensusReplay.choices true s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos ∨ 2^128  ≤  scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p  ≤  scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenRapid


/-! Checkpoint interface for the verified extended-horizon replay. -/
namespace OMA.Pair2331Census
open ElevenCensusReplay ElevenRapid

def layer (scale : ℕ) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let hi := ceiling s
  let C := max hi (scale*hi)
  if 2*s.denominator ≤ N then some [] else
  if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then none else
  some ((keep s hi C (ElevenCensusReplay.choices true s (floor s) C)).map (after s))

theorem unfold_run (scale k : ℕ) (s : Node) :
    ElevenRapid.run scale (k+1) s =
      ((layer scale s).map (fun xs => xs.all (ElevenRapid.run scale k))).getD false := by
  by_cases large : 2*s.denominator ≤ 2^s.twos
  · simp [ElevenRapid.run,layer,large]
  · simp only [ElevenRapid.run,layer,if_neg large]
    split <;> simp [List.all_map,Function.comp_def]

def showClosed (scale : ℕ) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s =>
    if refs.contains (k+1,s) then true else
    match layer scale s with
    | none => false
    | some xs => xs.all (showClosed scale refs k)

theorem showClosed_sound {scale : ℕ} {refs : List (ℕ × Node)}
    (known : ∀ p∈refs, ElevenRapid.run scale p.1 p.2 = true) :
    ∀ k s, showClosed scale refs k s = true → ElevenRapid.run scale k s = true := by
  intro k
  induction k with
  | zero =>
    intro s yes
    exact known (0,s) (by simpa [showClosed] using yes)
  | succ k ih =>
    intro s yes
    by_cases h : (k+1,s)∈refs
    · exact known (k+1,s) h
    · rw [unfold_run]
      cases hs : layer scale s with
      | none => simp [showClosed,h,hs] at yes
      | some ts =>
        have check : ts.all (showClosed scale refs k) = true := by
          simpa [showClosed,h,hs] using yes
        simp only [Option.map_some,Option.getD_some,List.all_eq_true]
        exact fun q hq => ih q (List.all_eq_true.mp check q hq)

end OMA.Pair2331Census

namespace OMA.Pair2331Census
open ElevenCensusReplay ElevenRapid

private structure Receipt where
  point : ℕ × Node
  proof : ElevenRapid.run 8 point.1 point.2 = true

private def conclude (p : ℕ × Node) (rs : List Receipt)
    (h : showClosed 8 (rs.map Receipt.point) p.1 p.2 = true) : Receipt := by
  refine ⟨p, showClosed_sound ?_ p.1 p.2 h⟩
  intro q hq
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
  exact r.proof

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt1 : Receipt :=
  conclude (30,⟨[37, 31, 137, 383],[1, 1],139206140181,38,384⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt2 : Receipt :=
  conclude (30,⟨[37, 31, 191, 367],[1, 1, 1],557904336201,40,368⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt3 : Receipt :=
  conclude (28,⟨[37, 31, 191, 383, 821],[],17704017881527,45,822⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt4 : Receipt :=
  conclude (18,⟨[191, 443, 1093, 7927, 8191, 24481],[],37780292570703307347521,76,24482⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt5 : Receipt :=
  conclude (13,⟨[191, 1093, 7927, 56701, 97927, 131071, 262111, 524287],[],42535312575332873518911815135987268433,126,524288⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt6 : Receipt :=
  conclude (15,⟨[191, 1093, 7927, 8191, 56701, 97927, 131071],[],2535316704823767652060610448079,102,131072⟩) [receipt5] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt7 : Receipt :=
  conclude (15,⟨[191, 1093, 7927, 12241, 56701, 131071, 262111],[],10141331687769906786268000427497,104,262112⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt8 : Receipt :=
  conclude (18,⟨[191, 1093, 7927, 8191, 12241, 28351],[],1208976103092993191547517,81,28352⟩) [receipt6, receipt7] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt9 : Receipt :=
  conclude (17,⟨[191, 443, 1093, 7927, 16381, 97927],[],302233149837147596141237,79,97928⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt10 : Receipt :=
  conclude (9,⟨[191, 1093, 7927, 131071, 6267367, 16777183, 33548287, 14864580607],[],2923003274926650592854247425320016356230295150203,162,14864580608⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt11 : Receipt :=
  conclude (11,⟨[191, 1093, 7927, 16381, 131071, 453631, 6267367, 16777183],[],43556144271068795846428311036948901140337,136,16777184⟩) [receipt10] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt12 : Receipt :=
  conclude (14,⟨[191, 1093, 7927, 16381, 131071, 391711, 453631, 524287],[],85070721512252260484269322313373374169,127,524288⟩) [receipt11] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt13 : Receipt :=
  conclude (14,⟨[1093, 7927, 16381, 131071, 391711, 524287, 676903],[],664615495067520304011922104156978767,120,676904⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt14 : Receipt :=
  conclude (17,⟨[191, 443, 1093, 7927, 12241, 16381, 131071],[],4951800713517137470526304941,93,131072⟩) [receipt12, receipt13] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt15 : Receipt :=
  conclude (20,⟨[191, 443, 1093, 6121, 7927, 8191],[],9446230579848655866761,74,8192⟩) [receipt4, receipt8, receipt9, receipt14] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt16 : Receipt :=
  conclude (20,⟨[191, 443, 991, 1093, 8191, 12241],[],2361662627594592889673,72,12242⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt17 : Receipt :=
  conclude (23,⟨[191, 443, 991, 1093, 3061],[],72098688169546163,57,3062⟩) [receipt15, receipt16] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt18 : Receipt :=
  conclude (27,⟨[31, 191, 383, 443, 547],[],141227090136271,48,548⟩) [receipt17] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt19 : Receipt :=
  conclude (27,⟨[37, 191, 383, 547, 743],[],282711274662217,49,744⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt20 : Receipt :=
  conclude (27,⟨[31, 191, 383, 547, 887],[],282772977315739,49,888⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt21 : Receipt :=
  conclude (27,⟨[37, 191, 383, 547, 991],[1],1131225598345587,51,992⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt22 : Receipt :=
  conclude (27,⟨[37, 31, 191, 383, 1093],[1],70708251685173,47,1094⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt23 : Receipt :=
  conclude (29,⟨[37, 31, 137, 191, 383],[1],8862790924857,44,384⟩) [receipt3, receipt18, receipt19, receipt20, receipt21, receipt22] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt24 : Receipt :=
  conclude (29,⟨[31, 137, 191, 443],[1],277059937881,39,444⟩) [] (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private def receipt25 : Receipt :=
  conclude (32,⟨[37, 23, 31],[1, 1, 1, 1],549173277,30,137⟩) [receipt1, receipt2, receipt23, receipt24] (by decide +kernel)

theorem checked_large :
    ElevenRapid.run 8 32 ⟨[37,23,31],[1,1,1,1],549173277,30,137⟩ = true :=
  receipt25.proof

end OMA.Pair2331Census

namespace OMA.Pair2331

open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

def root (parts : List ℕ) : Node :=
  ⟨[37, 23, 31], parts, 3^4 * 257 * 37 * 23 * 31, 30, 32⟩

private theorem count_zero_of_budget {S : Finset ℕ}
    (hs : ∑ p ∈ S, cost p = 4) {j : ℕ} (hj : 4 < j) : count S j = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpS, he⟩ := Finset.mem_filter.mp hp
  have hle := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hpS
  omega

theorem root_realizes {a : ℕ} {S : Finset ℕ}
    (prime : ∀ r ∈ S, 31 < r ∧ r.Prime ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (balance : (2^a+1)*2^30*(∏ r ∈ S,(r+1)) =
      2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ S,r))
    (no257 : ∀ r ∈ S, ¬257 ∣ r+1) (budget : ∑ r ∈ S,cost r = 4)
    {parts : List ℕ} (sum : parts.sum = 4) (positive : 0 ∉ parts)
    (counts : ∀ j, 0 < j → parts.count j = count S j) :
    Realizes true a (root parts) S := by
  let O : Finset ℕ := ([37,23,31] : List ℕ).toFinset
  have eq : O = {37,23,31} := by decide
  have den : denominator 4 O = 3^4 * 257 * 37 * 23 * 31 := by decide
  have state : State a 30 4 O S := by
    refine ⟨?_,?_,?_,no257,budget,?_⟩
    · intro p hp
      rw [eq] at hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    · intro p hp
      exact ⟨(prime p hp).2.1, by have := (prime p hp).1; omega⟩
    · rw [eq]
      refine Finset.disjoint_left.mpr fun p hp hpS => ?_
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact (prime 37 hpS).2.2 (by decide)
      · have := (prime 23 hpS).1
        omega
      · have := (prime 31 hpS).1
        omega
    · simpa only [den] using balance
  refine ⟨?_,?_,?_,positive,counts,?_,?_,?_,?_⟩
  · simpa only [root,sum] using state
  · simpa only [root,sum] using den.symm
  · change ([37,23,31] : List ℕ).Nodup
    decide
  · simp only [root,sum]
    decide
  · intro p hp
    change 32 ≤ p
    have := (prime p hp).1
    omega
  · apply Finset.disjoint_left.mpr
    intro p hp hpS
    have hx : (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) := by decide
    exact (prime p hpS).2.2 (hx hp)
  · change 2 ≤ 32
    decide

end OMA.Pair2331

/-! The four unit valuations in the paired-prime branch have a small
least-prime census. Only the portion above 136 needs a recursive check. -/
namespace OMA.Pair2331Four

open Finset Pair2331 ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

private def ones : List ℕ := [1,1,1,1]

private def rootAt (lower : ℕ) : Node := { root ones with first := lower }

private theorem fits_ones {a : ℕ} {S : Finset ℕ}
    (prime : ∀ r ∈ S, 31 < r ∧ r.Prime ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (balance : (2^a+1)*2^30*(∏ r ∈ S,(r+1)) =
      2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ S,r))
    (no257 : ∀ r ∈ S, ¬257 ∣ r+1) (budget : ∑ r ∈ S,cost r = 4)
    (small : ∀ r ∈ S,cost r≤2) (noTwo : count S 2 = 0) :
    Realizes true a (rootAt 32) S := by
  have small' (p : ℕ) (hp : p∈S) : cost p≤1 := by
    have h := small p hp
    by_contra! fail
    have hc : cost p=2 := by omega
    have hpos := count_pos hp
    rw [hc,noTwo] at hpos
    omega
  have zero (j : ℕ) (hj : 1<j) : count S j=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpS,hcost⟩ := Finset.mem_filter.mp hp
    have := small' p hpS
    omega
  have onesCount : count S 1=4 := by
    have hv := (partition_value S (fun p hp => (small' p hp).trans (by decide : 1≤5))).trans budget
    simpa [value,partition,zero] using hv
  change Realizes true a (root ones) S
  apply root_realizes prime balance no257 budget (by decide) (by decide)
  intro j jpos
  by_cases e : j=1
  · subst j
    simpa [ones] using onesCount.symm
  · have high : 1<j := by omega
    simp [ones,zero j high,Ne.symm e]

private theorem raise_minimum {a : ℕ} {S : Finset ℕ}
    (r : Realizes true a (rootAt 32) S) (h : ∀ p∈S,137≤p) :
    Realizes true a (rootAt 137) S :=
  ⟨r.state,r.den,r.nodup,r.noZero,r.counts,r.small,h,r.fixed,by decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
private theorem closed_large_minimum :
    ElevenRapid.run 8 32 (rootAt 137) = true := Pair2331Census.checked_large

private theorem minimum_catalog :
    ∀ p∈choices true (rootAt 32) (floor (rootAt 32)) (ceiling (rootAt 32)),
      p < 137 → p ∈ ({47,61,73,127} : Finset ℕ) := by decide +kernel

theorem allowed_minimum {a : ℕ} {S : Finset ℕ}
    (ha : 262≤a)
    (prime : ∀ r ∈ S, 31 < r ∧ r.Prime ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (balance : (2^a+1)*2^30*(∏ r ∈ S,(r+1)) =
      2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ S,r))
    (no257 : ∀ r ∈ S, ¬257 ∣ r+1) (budget : ∑ r ∈ S,cost r = 4)
    (small : ∀ r ∈ S,cost r≤2) (noTwo : count S 2 = 0) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ p∈({47,61,73,127} : Finset ℕ) := by
  have r := fits_ones prime balance no257 budget small noTwo
  obtain ⟨p,pm,ps,minp,_⟩ := next_live r ha (by decide) (by decide) (by decide)
  have ht : p<137 := by
    by_contra! h
    exact ElevenRapid.run_sound ha 8 32
      (raise_minimum r (fun q hq => h.trans (minp q hq))) closed_large_minimum
  exact ⟨p,ps,minp,minimum_catalog p pm ht⟩

end OMA.Pair2331Four

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro a S ha pr bal lock budget small noneTwo
  exact OMA.Pair2331Four.allowed_minimum ha pr bal lock budget small noneTwo
