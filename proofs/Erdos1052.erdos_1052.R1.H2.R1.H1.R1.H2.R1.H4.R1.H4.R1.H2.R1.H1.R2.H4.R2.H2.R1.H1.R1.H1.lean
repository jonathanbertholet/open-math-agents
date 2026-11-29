import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1

-- Credit: @jonathanbertholet

/-! The finite prefix test for the repeated-17 branch with supplier 15493.
The path estimate and geometric tail bounds come from the ancestor reduction. -/
namespace OMA.RepeatedSeventeenPrefix

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti B_step exists_child fiber_bound one_add_le_B path_bound two_mul_le
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound)

private def core : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,15493}
private def free (W : Finset ℕ) : Finset ℕ := W.filter (fun r => ∀ p ∈ W, ¬ r ∣ p+1)
private def gain (p : ℕ) : ℚ := 1+1/(p:ℚ)
private def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def need : ℚ := 2 / (1 + 1 / (2:ℚ)^128)^2

private structure Ledger (P : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, q.Prime ∧ q ≠ 2
  exclude : ∀ q ∈ P, q ≠ 17 ∧ q ≠ 271 ∧ q ≠ 487
  residue : ∀ q ∈ P, q ≠ 3 → q ≠ 11 → q % 3 = 1
  closure : ∀ q ∈ P, ∀ r, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ q+1 → r ∈ P
  unique : ∀ q ∈ P, ∀ q' ∈ P, ∀ r, r.Prime → r ≠ 2 → r ≠ 17 →
    r ∣ q+1 → r ∣ q'+1 → q = q'
  squarefree : ∀ q ∈ P, ∀ r, r.Prime → r ≠ 2 → r ≠ 17 → ¬ r^2 ∣ q+1
  lower : need ≤ ∏ q ∈ P, gain q

private theorem weight_one_le {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (one_add_le_B hp)

private def cut (j : ℕ) : ℕ :=
  match j with
  | 0 => 23
  | 1 => 18
  | 2 => 14
  | 3 => 10
  | 4 => 6
  | 5 => 2
  | _ => 0

private def smallRoots : Finset ℕ :=
  {577,1087,2311,8191,78607,131071,524287,1114111,2367487,2672671}

private def rootTail (j : ℕ) : ℚ :=
  if j < 6 then
    let u := (2:ℚ)^(cut j) * 17^j
    u/(u-2)
  else (17:ℚ)^6 / ((17:ℚ)^6-3)

private def rootDivisor : ℕ → ℕ → ℕ
  | 0, 9 => 7
  | 0, 11 => 23
  | 0, 15 => 7
  | 0, 21 => 7
  | 0, 23 => 47
  | 1, 8 => 19
  | 1, 10 => 13
  | 1, 12 => 179
  | 1, 14 => 223
  | 1, 18 => 59
  | 2, 5 => 7
  | 2, 7 => 71
  | 2, 9 => 79
  | 2, 11 => 7
  | 3, 2 => 43
  | 3, 6 => 13
  | 3, 8 => 157
  | 3, 10 => 101
  | 4, 1 => 7
  | 4, 3 => 167
  | 5, 2 => 13
  | _, _ => 1

private def verifyRoot (j k : ℕ) : Bool :=
  let q := 2^k*17^j-1
  if 1≤k ∧ k≤cut j ∧ 2≤q ∧ q%3=1 ∧ q≠271 ∧ q∉core then
    decide (q∈smallRoots ∨ (1<rootDivisor j k ∧ rootDivisor j k<q ∧ rootDivisor j k∣q))
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem roots_checked :
    ((List.range 6).all fun j => (List.range 24).all (verifyRoot j)) = true := by
  decide +kernel

private theorem root_table (j : Fin 6) (k : Fin 24)
    (hk : 1≤k.val) (hc : k.val ≤ cut j.val) :
    let q := 2^k.val*17^j.val-1
    2 ≤ q → q % 3 = 1 → q ≠ 271 → q ∉ core → q ∈ smallRoots ∨
      (1 < rootDivisor j.val k.val ∧ rootDivisor j.val k.val < q ∧
       rootDivisor j.val k.val ∣ q) := by
  intro q hq hr hn hf
  have row := List.all_eq_true.mp roots_checked j.val (List.mem_range.mpr j.isLt)
  have item := List.all_eq_true.mp row k.val (List.mem_range.mpr k.isLt)
  unfold verifyRoot at item
  have cond : 1≤k.val ∧ k.val≤cut j.val ∧ 2≤q ∧ q%3=1 ∧ q≠271 ∧ q∉core :=
    ⟨hk,hc,hq,hr,hn,hf⟩
  rw [if_pos cond] at item
  exact of_decide_eq_true item

private theorem small_root_check (j : Fin 6) (k : Fin 24) (hk : 1 ≤ k.val)
    (hcut : k.val ≤ cut j.val) :
    let q := 2^k.val*17^j.val-1
    q.Prime → q % 3 = 1 → q ≠ 271 → q ∉ core → q ∈ smallRoots := by
  intro q pr res absent fresh
  rcases root_table j k hk hcut pr.two_le res absent fresh with found | ⟨lo,hi,hd⟩
  · exact found
  · rcases (Nat.dvd_prime pr).mp hd with e | e <;> omega

private theorem root_bound (W Q : Finset ℕ) (d : ℕ)
    (hcore : core ⊆ W)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 271 ∧ q % 3 = 1 ∧ q ∉ W ∧ d ≤ q)
    (hform : ∀ q ∈ Q, ∃ k j : ℕ, 1 ≤ k ∧ q+1=2^k*17^j) :
    ∏ q ∈ Q, weight q ≤
      (∏ q ∈ smallRoots.filter (fun q => d ≤ q ∧ q ∉ W), weight q) *
      ∏ j ∈ range 7, rootTail j := by
  classical
  choose! K J hKJ using hform
  let V := Q.filter (fun q => q ∉ smallRoots)
  have wQ (q : ℕ) (hq : q ∈ Q) : 0 ≤ weight q :=
    zero_le_one.trans (weight_one_le (hQ q hq).1.two_le)
  have wR (q : ℕ) (hq : q ∈ smallRoots) : 1 ≤ weight q :=
    weight_one_le ((by decide : ∀ x ∈ smallRoots, 2 ≤ x) q hq)
  have small : ∏ q ∈ Q.filter (fun q => q ∈ smallRoots), weight q ≤
      ∏ q ∈ smallRoots.filter (fun q => d ≤ q ∧ q ∉ W), weight q := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro q h
      obtain ⟨hq, hs⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hs,(hQ q hq).2.2.2.2,(hQ q hq).2.2.2.1⟩
    · exact fun q h => wQ q (Finset.mem_filter.mp h).1
    · exact fun q h _ => wR q (Finset.mem_filter.mp h).1
  have fiber (j : ℕ) (hj : j ∈ range 7) :
      ∏ q ∈ V.filter (fun q => min (J q) 6 = j), weight q ≤ rootTail j := by
    let F := V.filter (fun q => min (J q) 6 = j)
    have data (q : ℕ) (hq : q ∈ F) :
        q ∈ Q ∧ q ∉ smallRoots ∧ min (J q) 6 = j := by
      obtain ⟨hqv, e⟩ := Finset.mem_filter.mp hq
      exact ⟨(Finset.mem_filter.mp hqv).1, (Finset.mem_filter.mp hqv).2, e⟩
    by_cases lo : j < 6
    · let u := 2^(cut j)*17^j
      have hu : 3 ≤ u := by dsimp [u]; interval_cases j <;> decide
      have b := fiber_bound hu F (fun q hq => by
        obtain ⟨qq,sq,jq⟩ := data q hq
        have Jq : J q = j := by omega
        obtain ⟨kpos,eq⟩ := hKJ q qq
        have wide : cut j < K q := by
          by_contra! h
          have cutBound : cut j < 24 := by interval_cases j <;> decide
          have small := small_root_check ⟨j,lo⟩ ⟨K q,h.trans_lt cutBound⟩ kpos h
          obtain ⟨pr,no271,mod3,nW,_⟩ := hQ q qq
          have ep : 2^(K q)*17^j-1 = q := by rw [Jq] at eq; omega
          dsimp at small
          rw [ep] at small
          exact sq (small pr mod3 no271 (fun hq => nW (hcore hq)))
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le wide.le
        refine ⟨t, by omega, ?_⟩
        rw [Jq, ht, pow_add] at eq
        simpa [u, mul_assoc, mul_comm, mul_left_comm] using eq)
      simpa [F, rootTail, lo, u, weight] using b
    · have jlt := Finset.mem_range.mp hj
      have j6 : j = 6 := by omega
      subst j
      simpa [F, rootTail, weight] using
        zleaf_bound (show 4 ≤ 17 by decide) 6 (by decide) F (fun q hq => by
          obtain ⟨kpos, eq⟩ := hKJ q (data q hq).1
          exact ⟨K q,J q,kpos,by have := (data q hq).2.2; omega,eq⟩)
  have large : ∏ q ∈ V, weight q ≤ ∏ j ∈ range 7, rootTail j := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => min (J q) 6)
      (t := range 7) (fun q _ => Finset.mem_range.mpr (by omega))]
    exact Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq =>
      wQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) fiber
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q ∈ smallRoots) weight]
  exact mul_le_mul small large
    (Finset.prod_nonneg fun q hq => wQ q (Finset.mem_filter.mp hq).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (wR q (Finset.mem_filter.mp hq).1))

private def cap (W : Finset ℕ) (d : ℕ) : ℚ :=
  (∏ q ∈ W, gain q) *
  ((∏ r ∈ free W, weight (max d (2*r-1))) *
    ((∏ q ∈ smallRoots.filter (fun q => d ≤ q ∧ q ∉ W), weight q) *
     ∏ j ∈ range 7, rootTail j))

private theorem tail_bound (P W : Finset ℕ) (d : ℕ) (hP : Ledger P)
    (hcore : core ⊆ W) (hWP : W ⊆ P) (hd : 3 ≤ d)
    (hlo : ∀ q ∈ P \ W, d ≤ q) : need ≤ cap W d := by
  classical
  let T := P \ W
  have inP {q : ℕ} (hq : q ∈ T) : q ∈ P := (Finset.mem_sdiff.mp hq).1
  have notW {q : ℕ} (hq : q ∈ T) : q ∉ W := (Finset.mem_sdiff.mp hq).2
  obtain ⟨g,hg⟩ := exists_child ({17} : Finset ℕ)
  have gprops {q : ℕ} (h : g q ≠ 1) : (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 17 := by
    simpa using (hg q).2.2.1 h
  have doubled {q : ℕ} (hq : q∈T) (h : g q≠1) : 2*g q ≤ q+1 :=
    two_mul_le (gprops h).1 (gprops h).2.1 (hP.prime _ (inP hq)).1
      (hP.prime _ (inP hq)).2 (hg q).1
  have uniq {q q' : ℕ} (hq : q ∈ T) (hq' : q' ∈ T)
      (h : g q ≠ 1) (eq : g q = g q') : q = q' :=
    hP.unique q (inP hq) q' (inP hq') _ (gprops h).1 (gprops h).2.1
      (gprops h).2.2 (hg q).1 (by rw [eq]; exact (hg q').1)
  have ht {q : ℕ} (hq : g q∈T) : g q ≠ 1 := (hP.prime _ (inP hq)).1.ne_one
  let R := T.filter (fun q => g q ∉ T)
  have paths : ∏ q∈T, gain q ≤ ∏ q∈R, weight q :=
    path_bound g weight T.card T rfl
      (fun q hq => (hP.prime _ (inP hq)).1.pos)
      (fun q hq hm => by
        have htwo := doubled hq (ht hm)
        have hge := (gprops (ht hm)).1.two_le
        omega)
      (fun q hq q' hq' hm eq => uniq hq hq' (ht hm) eq)
      (fun q hq => one_add_le_B (hP.prime _ (inP hq)).1.two_le)
      (fun q hq hm => B_step (gprops (ht hm)).1.two_le (doubled hq (ht hm)))
  let A := R.filter (fun q => g q ≠ 1)
  let B := R.filter (fun q => g q = 1)
  have An (q : ℕ) (hq : q ∈ A) : q ∈ T ∧ g q ∉ T ∧ g q ≠ 1 := by
    obtain ⟨qR,h⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_filter.mp qR).1,(Finset.mem_filter.mp qR).2,h⟩
  have Bn (q : ℕ) (hq : q ∈ B) : q ∈ T ∧ g q = 1 := by
    obtain ⟨qR,h⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_filter.mp qR).1,h⟩
  have ww (q : ℕ) (h : q∈T) : 0 ≤ weight q :=
    zero_le_one.trans (weight_one_le (hP.prime q (inP h)).1.two_le)
  have gfree (q : ℕ) (hq : q ∈ A) : g q ∈ free W := by
    obtain ⟨qT,ngT,ng1⟩ := An q hq
    obtain ⟨hpr,h2,h17⟩ := gprops ng1
    have gp := hP.closure q (inP qT) (g q) hpr h2 h17 (hg q).1
    have gw : g q ∈ W := by by_contra hw; exact ngT (Finset.mem_sdiff.mpr ⟨gp,hw⟩)
    refine Finset.mem_filter.mpr ⟨gw,?_⟩
    intro x hx hdvd
    have e := hP.unique q (inP qT) x (hWP hx) _ hpr h2 h17 (hg q).1 hdvd
    exact notW qT (e.symm ▸ hx)
  have Amaj : ∏ q∈A, weight q ≤ ∏ r∈free W, weight (max d (2*r-1)) := by
    calc
      ∏ q∈A, weight q ≤ ∏ q∈A, weight (max d (2*g q-1)) := by
        apply Finset.prod_le_prod (fun q hq => ww q (An q hq).1)
        intro q hq
        obtain ⟨qT,_,ng1⟩ := An q hq
        apply B_anti (by omega)
        exact max_le (hlo q qT) (by have := doubled qT ng1; omega)
      _ = ∏ r∈A.image g, weight (max d (2*r-1)) := by
        rw [Finset.prod_image]
        exact fun x hx y hy hxy => uniq (An x hx).1 (An y hy).1 (An x hx).2.2 hxy
      _ ≤ ∏ r∈free W, weight (max d (2*r-1)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro r hr
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
          exact gfree q hq
        · exact fun _ _ => zero_le_one.trans (weight_one_le (by omega))
        · exact fun _ _ _ => weight_one_le (by omega)
  have Bmaj := root_bound W B d hcore (fun q hq => by
    obtain ⟨hT,_⟩ := Bn q hq
    have n3 : q ≠ 3 := fun e => notW hT (e.symm ▸ hcore (by decide))
    have n11 : q ≠ 11 := fun e => notW hT (e.symm ▸ hcore (by decide))
    exact ⟨(hP.prime _ (inP hT)).1,(hP.exclude _ (inP hT)).2.1,
      hP.residue q (inP hT) n3 n11, notW hT, hlo q hT⟩) (fun q hq => by
    obtain ⟨hT,e⟩ := Bn q hq
    obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=17) (by omega)
      (fun r hr h2 hdvd => by simpa using (hg q).2.1 e r hr h2 hdvd)
    refine ⟨k,j,?_,eq⟩
    by_contra! h
    have ek : k=0 := by omega
    simp only [ek,pow_zero,one_mul] at eq
    have ho : Odd (17^j:ℕ) := (by decide : Odd (17:ℕ)).pow
    rw [← eq] at ho
    have h1 := Nat.odd_iff.mp ((hP.prime _ (inP hT)).1.odd_of_ne_two (hP.prime _ (inP hT)).2)
    have h2 := Nat.odd_iff.mp ho
    omega)
  have split : (∏ q∈A, weight q) * (∏ q∈B, weight q) = ∏ q∈R, weight q := by
    simpa only [A,B,not_ne_iff] using Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1) weight
  have rem := paths.trans (show ∏ q∈R, weight q ≤
      (∏ r∈free W, weight (max d (2*r-1))) *
        ((∏ q∈smallRoots.filter (fun q => d ≤ q ∧ q ∉ W), weight q) *
         ∏ j∈range 7, rootTail j) from by
    rw [← split]
    exact mul_le_mul Amaj Bmaj
      (Finset.prod_nonneg fun q hq => ww q (Bn q hq).1)
      (Finset.prod_nonneg fun _ _ => zero_le_one.trans (weight_one_le (by omega))))
  have unite : W ∪ T = P := by
    ext q
    have imp : q ∈ W → q ∈ P := fun h => hWP h
    simp only [T, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have disj : Disjoint W T := Finset.disjoint_sdiff
  calc
    need ≤ ∏ q∈P, gain q := hP.lower
    _ = (∏ q∈W, gain q) * (∏ q∈T, gain q) := by rw [← unite, Finset.prod_union disj]
    _ ≤ cap W d := mul_le_mul_of_nonneg_left rem
      (Finset.prod_nonneg fun q _ => by unfold gain; positivity)

end OMA.RepeatedSeventeenPrefix

namespace OMA.RepeatedSeventeenPrefix

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le facts)

private def allowedSupport : Finset ℕ := core ∪ {577,823,1087,1153,2143,2311,4621,5503,8191,9241}
private def potential : Finset ℕ := {97,181,223,241,307,337,373,433,571,577,601,727,823,853,883,937,967,991,1087,1117,1153,1231,1567,1663,1693,1741,1777,1951,2143,2287,2311,2617,2677,2683,3037,3301,3331,3583,3697,3967,4003,4153,4621,4801,4861,5323,5407,5503,5641,6271,6343,6967,7687,7873,8191,8431,8623,9151,9241,9463,9547,9631,10093,10477,10663,10711,11491,11593}

private def eligible (W : Finset ℕ) (q : ℕ) : Prop :=
  ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 17 ∨ (r ∈ free W ∧ ¬ r^2 ∣ q+1)

private def trial : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109}
private def primorial : ℕ := 279734996817854936178276161872067809674997230
private def divisor : ℕ := 757096585294375001326191833215572534698669139023313986789376

private def domain (F : Finset ℕ) : ℕ := 2^13 * 17^3 * ∏ r∈F, r

private theorem divisor_value : divisor = domain allowedSupport := by decide

private def coarse (q : ℕ) : Bool :=
  if q % 3 ≠ 1 then false
  else if ¬ q+1 ∣ divisor then false
  else if 2≤q ∧ q≤12159 ∧ q≠271 ∧ q≠487 ∧ q≠17 ∧ q∉core
  then decide (q ∈ trial ∨ Nat.Coprime q primorial) else false

private def verifyChunk (j : ℕ) : Bool :=
  (List.range 512).all (fun n =>
    let q := 3*(j*512+n)+1
    if coarse q then decide (q∈potential) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem chunk_checks (m : Fin 8) : verifyChunk m.val = true := by
  fin_cases m <;> (decide +kernel)

private theorem check_universe (m : Fin 8) (n : Fin 512)
    (good : coarse (3*(m.val*512+n.val)+1) = true) : 3*(m.val*512+n.val)+1 ∈ potential := by
  have h := List.all_eq_true.mp (chunk_checks m) n.val (List.mem_range.mpr n.isLt)
  dsimp only at h
  simpa [good] using h

private theorem coarse_prime {q : ℕ} (hq : q.Prime) :
    q ∈ trial ∨ Nat.Coprime q primorial := by
  by_cases mem : q∈trial
  · exact Or.inl mem
  right
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  have eq : (∏ i∈trial,i) = primorial := by decide
  rw [← eq] at h
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  have pr : ∀ p∈trial, p.Prime := by decide
  exact mem (((Nat.prime_dvd_prime_iff_eq hq (pr p hp)).mp hd).symm ▸ hp)

private theorem shift_dvd {W F : Finset ℕ} {q : ℕ}
    (hF : free W ⊆ F) (pos : ∀ r ∈ F, r ≠ 0)
    (hsmall : q ≤ 12159) (shape : eligible W q) :
    q+1 ∣ domain F := by
  have dn : domain F ≠ 0 := by
    unfold domain
    exact mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr pos)
  have qn : q+1 ≠ 0 := by omega
  apply (Nat.factorization_le_iff_dvd qn dn).mp
  intro r
  by_cases rz : (q+1).factorization r = 0
  · simp [rz]
  have hmem : r ∈ (q+1).primeFactors := by
    exact Finsupp.mem_support_iff.mpr rz
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hmem
  rcases shape r hmem with rfl | rfl | ⟨freeR, sq⟩
  · have div13 : 2^13 ∣ domain F := by
      unfold domain
      exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have lower := (Nat.prime_two.pow_dvd_iff_le_factorization dn).mp div13
    have upper : (q+1).factorization 2 ≤ 13 := by
      by_contra! high
      have d := (Nat.prime_two.pow_dvd_iff_le_factorization qn).mpr
        (show 14 ≤ (q+1).factorization 2 by omega)
      have := Nat.le_of_dvd (by omega : 0<q+1) d
      norm_num at this
      omega
    exact upper.trans lower
  · have h17 : Nat.Prime 17 := by decide
    have div3 : 17^3 ∣ domain F := by
      unfold domain
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    have lower := (h17.pow_dvd_iff_le_factorization dn).mp div3
    have upper : (q+1).factorization 17 ≤ 3 := by
      by_contra! high
      have d := (h17.pow_dvd_iff_le_factorization qn).mpr
        (show 4 ≤ (q+1).factorization 17 by omega)
      have := Nat.le_of_dvd (by omega : 0<q+1) d
      norm_num at this
      omega
    exact upper.trans lower
  · have div1 : r ∣ domain F := by
      unfold domain
      exact (Finset.dvd_prod_of_mem id (hF freeR)).trans
        (dvd_mul_left _ _)
    have lower := (rp.dvd_iff_one_le_factorization dn).mp div1
    have upper : (q+1).factorization r ≤ 1 := by
      by_contra! h
      exact sq ((rp.pow_dvd_iff_le_factorization qn).mpr h)
    exact upper.trans lower

private def tailNumerator : ℕ := 5098084889803703336908720921478152512956530688
private def tailDenominator : ℕ := 5098072869905576966964033541917661454841304785

private def smallAt (W : Finset ℕ) (d : ℕ) : Finset ℕ :=
  smallRoots.filter (fun q => d ≤ q ∧ q ∉ W)

private def capNum (W : Finset ℕ) (d : ℕ) : ℕ :=
  (∏ q∈W, (q+1)) * ((∏ r∈free W, (max d (2*r-1)+1)) *
    ((∏ q∈smallAt W d, (q+1)) * tailNumerator))

private def capDen (W : Finset ℕ) (d : ℕ) : ℕ :=
  (∏ q∈W, q) * ((∏ r∈free W, (max d (2*r-1)-1)) *
    ((∏ q∈smallAt W d, (q-1)) * tailDenominator))

private theorem qprod (Q : Finset ℕ) (f g : ℕ → ℕ) :
    (∏ q∈Q, (f q : ℚ)/(g q : ℚ)) = ((∏ q∈Q, f q : ℕ):ℚ)/((∏ q∈Q, g q : ℕ):ℚ) := by
  simp only [Nat.cast_prod, Finset.prod_div_distrib]

private theorem weight_quot {q : ℕ} (hq : 2 ≤ q) :
    weight q = ((q+1:ℕ):ℚ)/((q-1:ℕ):ℚ) := by
  unfold weight
  push_cast [show 1≤q by omega] <;> rfl

private theorem cap_cross {W : Finset ℕ} {d : ℕ}
    (hW : ∀ q∈W, 2≤q) (hd : 2≤d)
    (strict : capNum W d * (2^128+1)^2 < 2*(2^128)^2 * capDen W d) :
    cap W d < need := by
  have old : ∏ q∈W, gain q = ∏ q∈W, ((q+1:ℕ):ℚ)/(q:ℚ) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by have := hW q hq; omega)
    unfold gain
    push_cast
    field_simp
  have anchored : ∏ r∈free W, weight (max d (2*r-1)) =
      ∏ r∈free W, ((max d (2*r-1)+1:ℕ):ℚ)/((max d (2*r-1)-1:ℕ):ℚ) :=
    Finset.prod_congr rfl fun r _ => weight_quot (by omega)
  have roots : ∏ q∈smallAt W d, weight q =
      ∏ q∈smallAt W d, ((q+1:ℕ):ℚ)/((q-1:ℕ):ℚ) := by
    apply Finset.prod_congr rfl
    intro q hq
    exact weight_quot (hd.trans (Finset.mem_filter.mp hq).2.1)
  have bounded : ∏ j∈range 7, rootTail j = (tailNumerator:ℚ)/tailDenominator := by
    decide +kernel
  have hdpos : 0 < capDen W d := by
    unfold capDen
    refine Nat.mul_pos (Finset.prod_pos fun q hq => by have := hW q hq; omega)
      (Nat.mul_pos (Finset.prod_pos fun r _ =>
        Nat.sub_pos_of_lt ((by decide : 1<2).trans_le (hd.trans (Nat.le_max_left _ _)))) ?_)
    refine Nat.mul_pos (Finset.prod_pos fun q hq => ?_) (by decide)
    exact Nat.sub_pos_of_lt ((by decide : 1<2).trans_le (hd.trans (Finset.mem_filter.mp hq).2.1))
  have capEq : cap W d = (capNum W d : ℚ)/(capDen W d : ℚ) := by
    change (∏ q∈W, gain q) * ((∏ r∈free W, weight (max d (2*r-1))) *
      ((∏ q∈smallAt W d, weight q) * ∏ j∈range 7, rootTail j)) = _
    rw [old, anchored, roots, bounded, qprod, qprod, qprod]
    simp only [capNum, capDen, Nat.cast_mul, div_mul_div_comm]
  have smallNeed : need = ((2*(2^128)^2:ℕ):ℚ)/(((2^128+1)^2:ℕ):ℚ) := by
    decide +kernel
  rw [capEq, smallNeed, div_lt_div_iff₀ (by exact_mod_cast hdpos) (by positivity)]
  exact_mod_cast strict

private def Closed (W : Finset ℕ) (lo : ℕ) : Prop :=
  ∀ P : Finset ℕ, Ledger P → W ⊆ P → (∀ q ∈ P \ W, lo ≤ q) → False

private theorem close_node {W children : Finset ℕ} {lo hi m : ℕ}
    (hcore : core ⊆ W) (huni : W ⊆ allowedSupport)
    (hhi : 2 ≤ hi ∧ hi ≤ 12159)
    (w2 : ∀ q∈W, 2≤q)
    (stop : capNum W (hi+1)*(2^128+1)^2 < 2*(2^128)^2*capDen W (hi+1))
    (domain_eq : domain (free W) = m)
    (screen : potential.filter (fun q => lo≤q ∧ q≤hi ∧ q∉W ∧ q+1∣m) ⊆ children)
    (close : ∀ q ∈ children, Closed (insert q W) (q+1)) : Closed W lo := by
  classical
  intro P hP hwP hlo
  have haveSmall : ∃ q ∈ P \ W, q ≤ hi := by
    by_contra! h
    have impossible := tail_bound P W (hi+1) hP hcore hwP (by omega)
      (fun q hq => by have := h q hq; omega)
    exact (not_le_of_gt (cap_cross w2 (by omega) stop)) impossible
  obtain ⟨a,ha,haHi⟩ := haveSmall
  have ne : (P \ W).Nonempty := ⟨a,ha⟩
  let q := (P \ W).min' ne
  have hq : q ∈ P \ W := Finset.min'_mem _ _
  have minq (p : ℕ) (hp : p ∈ P \ W) : q ≤ p := Finset.min'_le _ _ hp
  have qhi : q ≤ hi := (minq a ha).trans haHi
  obtain ⟨qP,nW⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨pr,q2⟩ := hP.prime q qP
  obtain ⟨n17,n271,n487⟩ := hP.exclude q qP
  have mod3 := hP.residue q qP (fun e => nW (e.symm ▸ hcore (by decide)))
    (fun e => nW (e.symm ▸ hcore (by decide)))
  have shape : eligible W q := by
    intro r hr
    obtain ⟨rpr,rd,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases r2 : r=2
    · exact Or.inl r2
    by_cases r17 : r=17
    · exact Or.inr (Or.inl r17)
    have rP := hP.closure q qP r rpr r2 r17 rd
    have hrlt : r < q := by
      have := two_mul_le rpr r2 pr q2 rd
      have := rpr.two_le
      omega
    have rw : r ∈ W := by
      by_contra nrw
      exact (not_le_of_gt hrlt) (minq r (Finset.mem_sdiff.mpr ⟨rP,nrw⟩))
    refine Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨rw,?_⟩,hP.squarefree q qP r rpr r2 r17⟩)
    intro x hx hd
    have eq := hP.unique q qP x (hwP hx) r rpr r2 r17 rd hd
    exact nW (eq.symm ▸ hx)
  have qsmall := qhi.trans hhi.2
  have d : (q / 3) / 512 < 8 := by omega
  have r : (q / 3) % 512 < 512 := by omega
  have rep : 3*((q/3)/512*512 + (q/3)%512)+1 = q := by omega
  have cp := check_universe ⟨(q/3)/512,d⟩ ⟨(q/3)%512,r⟩
  dsimp only at cp
  rw [rep] at cp
  have good : coarse q = true := by
    unfold coarse
    have h : q+1 ∣ divisor := by
      rw [divisor_value]
      exact shift_dvd ((Finset.filter_subset _ _).trans huni) (by decide) qsmall shape
    rw [if_neg (by simpa using mod3), if_neg (by simpa using h),
      if_pos ⟨pr.two_le,qsmall,n271,n487,n17,fun h => nW (hcore h)⟩]
    exact decide_eq_true (coarse_prime pr)
  have qpot := cp good
  have localDvd : q+1 ∣ m := by
    rw [← domain_eq]
    exact shift_dvd Finset.Subset.rfl
      (fun r hr => (hP.prime _ (hwP (Finset.mem_filter.mp hr).1)).1.ne_zero) qsmall shape
  have chosen := screen (Finset.mem_filter.mpr ⟨qpot,hlo q hq,qhi,nW,localDvd⟩)
  apply close q chosen P hP (Finset.insert_subset qP hwP)
  intro p hp
  obtain ⟨pP,hp'⟩ := Finset.mem_sdiff.mp hp
  have hne : p ≠ q := fun e => hp' (e.symm ▸ Finset.mem_insert_self q W)
  have nold : p ∉ W := fun e => hp' (Finset.mem_insert_of_mem e)
  have lower := minq p (Finset.mem_sdiff.mpr ⟨pP,nold⟩)
  omega

set_option maxHeartbeats 0 in
private theorem node43 : Closed (insert 1087 core) 1088 := by
  have hfree : free (insert 1087 core) = {43,67,103,1087,15493} := by decide +kernel
  have hroots : smallAt (insert 1087 core) 1388 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1087 core)) (lo := 1088) (children := ∅) (hi := 1387) (m := 201132501835758542848)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node42 : Closed (insert 1087 (insert 823 core)) 1088 := by
  have hfree : free (insert 1087 (insert 823 core)) = {43,67,823,1087,15493} := by decide +kernel
  have hroots : smallAt (insert 1087 (insert 823 core)) 1931 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1087 (insert 823 core))) (lo := 1088) (children := ∅) (hi := 1930) (m := 1607107271949798842368)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node41 : Closed (insert 823 core) 824 := by
  have hfree : free (insert 823 core) = {43,67,823,15493} := by decide +kernel
  have hroots : smallAt (insert 823 core) 1088 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 823 core)) (lo := 824) (children := {1087}) (hi := 1087) (m := 1478479551011774464)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node42

set_option maxHeartbeats 0 in
private theorem node40 : Closed (insert 2143 (insert 1153 (insert 577 core))) 2144 := by
  have hfree : free (insert 2143 (insert 1153 (insert 577 core))) = {43,103,1153,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 1153 (insert 577 core))) 2270 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 1153 (insert 577 core)))) (lo := 2144) (children := ∅) (hi := 2269) (m := 6823848672965950824448)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node39 : Closed (insert 1153 (insert 577 core)) 1154 := by
  have hfree : free (insert 1153 (insert 577 core)) = {43,67,103,1153,15493} := by decide +kernel
  have hroots : smallAt (insert 1153 (insert 577 core)) 2226 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1153 (insert 577 core))) (lo := 1154) (children := {2143}) (hi := 2225) (m := 213344778856144986112)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node40

set_option maxHeartbeats 0 in
private theorem node38 : Closed (insert 2311 (insert 1087 (insert 577 core))) 2312 := by
  have hfree : free (insert 2311 (insert 1087 (insert 577 core))) = {43,67,103,577,1087,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 1087 (insert 577 core))) 2833 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 1087 (insert 577 core)))) (lo := 2312) (children := ∅) (hi := 2832) (m := 268199531175386721685037056)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node37 : Closed (insert 2311 (insert 2143 (insert 1087 (insert 577 core)))) 2312 := by
  have hfree : free (insert 2311 (insert 2143 (insert 1087 (insert 577 core)))) = {43,103,577,1087,2143,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 2143 (insert 1087 (insert 577 core)))) 3081 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 2143 (insert 1087 (insert 577 core))))) (lo := 2312) (children := ∅) (hi := 3080) (m := 8578382019535130515985588224)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node36 : Closed (insert 2143 (insert 1087 (insert 577 core))) 2144 := by
  have hfree : free (insert 2143 (insert 1087 (insert 577 core))) = {43,103,577,1087,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 1087 (insert 577 core))) 2319 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 1087 (insert 577 core)))) (lo := 2144) (children := {2311}) (hi := 2318) (m := 3711978372797546739933184)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node37

set_option maxHeartbeats 0 in
private theorem node35 : Closed (insert 2311 (insert 1153 (insert 1087 (insert 577 core)))) 2312 := by
  have hfree : free (insert 2311 (insert 1153 (insert 1087 (insert 577 core)))) = {43,67,103,1087,1153,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 1153 (insert 1087 (insert 577 core)))) 3755 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 1153 (insert 1087 (insert 577 core))))) (lo := 2312) (children := ∅) (hi := 3754) (m := 535934245139031005377552384)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node34 : Closed (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 577 core))))) 2312 := by
  have hfree : free (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 577 core))))) = {43,103,1087,1153,2143,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 577 core))))) 4537 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 577 core)))))) (lo := 2312) (children := ∅) (hi := 4536) (m := 17141896825864827530210369536)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node33 : Closed (insert 2143 (insert 1153 (insert 1087 (insert 577 core)))) 2144 := by
  have hfree : free (insert 2143 (insert 1153 (insert 1087 (insert 577 core)))) = {43,103,1087,1153,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 1153 (insert 1087 (insert 577 core)))) 3083 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 1153 (insert 1087 (insert 577 core))))) (lo := 2144) (children := {2311}) (hi := 3082) (m := 7417523507513988546174976)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node34

set_option maxHeartbeats 0 in
private theorem node32 : Closed (insert 1153 (insert 1087 (insert 577 core))) 1154 := by
  have hfree : free (insert 1153 (insert 1087 (insert 577 core))) = {43,67,103,1087,1153,15493} := by decide +kernel
  have hroots : smallAt (insert 1153 (insert 1087 (insert 577 core))) 2834 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1153 (insert 1087 (insert 577 core)))) (lo := 1154) (children := {2143,2311}) (hi := 2833) (m := 231905774616629599903744)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact node33
    · exact node35

set_option maxHeartbeats 0 in
private theorem node31 : Closed (insert 1087 (insert 577 core)) 1088 := by
  have hfree : free (insert 1087 (insert 577 core)) = {43,67,103,577,1087,15493} := by decide +kernel
  have hroots : smallAt (insert 1087 (insert 577 core)) 2312 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1087 (insert 577 core))) (lo := 1088) (children := {1153,2143,2311}) (hi := 2311) (m := 116053453559232679223296)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact node32
    · exact node36
    · exact node38

set_option maxHeartbeats 0 in
private theorem node30 : Closed (insert 2311 (insert 823 (insert 577 core))) 2312 := by
  have hfree : free (insert 2311 (insert 823 (insert 577 core))) = {43,67,577,823,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 823 (insert 577 core))) 2478 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 823 (insert 577 core)))) (lo := 2312) (children := ∅) (hi := 2477) (m := 1971474121857997623697408)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node29 : Closed (insert 2311 (insert 2143 (insert 823 (insert 577 core)))) 2312 := by
  have hfree : free (insert 2311 (insert 2143 (insert 823 (insert 577 core)))) = {43,577,823,2143,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 2143 (insert 823 (insert 577 core)))) 2611 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 2143 (insert 823 (insert 577 core))))) (lo := 2312) (children := ∅) (hi := 2610) (m := 63057746912562521008709632)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node28 : Closed (insert 2143 (insert 823 (insert 577 core))) 2144 := by
  have hfree : free (insert 2143 (insert 823 (insert 577 core))) = {43,577,823,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 823 (insert 577 core))) 2312 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 823 (insert 577 core)))) (lo := 2144) (children := {2311}) (hi := 2311) (m := 27285913852255526182912)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node29

set_option maxHeartbeats 0 in
private theorem node27 : Closed (insert 2311 (insert 1153 (insert 823 (insert 577 core)))) 2312 := by
  have hfree : free (insert 2311 (insert 1153 (insert 823 (insert 577 core)))) = {43,67,823,1153,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 1153 (insert 823 (insert 577 core)))) 3378 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 1153 (insert 823 (insert 577 core))))) (lo := 2312) (children := ∅) (hi := 3377) (m := 3939531477473607036608512)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node26 : Closed (insert 2311 (insert 2143 (insert 1153 (insert 823 (insert 577 core))))) 2312 := by
  have hfree : free (insert 2311 (insert 2143 (insert 1153 (insert 823 (insert 577 core))))) = {43,823,1153,2143,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 2143 (insert 1153 (insert 823 (insert 577 core))))) 4170 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 2143 (insert 1153 (insert 823 (insert 577 core)))))) (lo := 2312) (children := ∅) (hi := 4169) (m := 126006208301879699693314048)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node25 : Closed (insert 2143 (insert 1153 (insert 823 (insert 577 core)))) 2144 := by
  have hfree : free (insert 2143 (insert 1153 (insert 823 (insert 577 core)))) = {43,823,1153,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 1153 (insert 823 (insert 577 core)))) 2611 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 1153 (insert 823 (insert 577 core))))) (lo := 2144) (children := {2311}) (hi := 2610) (m := 54524538425737645907968)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node26

set_option maxHeartbeats 0 in
private theorem node24 : Closed (insert 1153 (insert 823 (insert 577 core))) 1154 := by
  have hfree : free (insert 1153 (insert 823 (insert 577 core))) = {43,67,823,1153,15493} := by decide +kernel
  have hroots : smallAt (insert 1153 (insert 823 (insert 577 core))) 2479 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1153 (insert 823 (insert 577 core)))) (lo := 1154) (children := {2143,2311}) (hi := 2478) (m := 1704686922316575956992)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact node25
    · exact node27

set_option maxHeartbeats 0 in
private theorem node23 : Closed (insert 2311 (insert 1087 (insert 823 (insert 577 core)))) 2312 := by
  have hfree : free (insert 2311 (insert 1087 (insert 823 (insert 577 core)))) = {43,67,577,823,1087,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 1087 (insert 823 (insert 577 core)))) 4311 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 1087 (insert 823 (insert 577 core))))) (lo := 2312) (children := ∅) (hi := 4310) (m := 2142992370459643416959082496)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node22 : Closed (insert 4621 (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core)))))) 4622 := by
  have hfree : free (insert 4621 (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core)))))) = {43,577,823,1087,2143,4621,15493} := by decide +kernel
  have hroots : smallAt (insert 4621 (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core)))))) 5359 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 4621 (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core))))))) (lo := 4622) (children := ∅) (hi := 5358) (m := 137057881999553518915973914624)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node21 : Closed (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core))))) 2312 := by
  have hfree : free (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core))))) = {43,577,823,1087,2143,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core))))) 5221 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 2143 (insert 1087 (insert 823 (insert 577 core)))))) (lo := 2312) (children := {4621}) (hi := 5220) (m := 68543770893955460336467369984)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node22

set_option maxHeartbeats 0 in
private theorem node20 : Closed (insert 2143 (insert 1087 (insert 823 (insert 577 core)))) 2144 := by
  have hfree : free (insert 2143 (insert 1087 (insert 823 (insert 577 core)))) = {43,577,823,1087,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 1087 (insert 823 (insert 577 core)))) 3559 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 1087 (insert 823 (insert 577 core))))) (lo := 2144) (children := {2311}) (hi := 3558) (m := 29659788357401756960825344)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node21

set_option maxHeartbeats 0 in
private theorem node19 : Closed (insert 5503 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) 5504 := by
  have hfree : free (insert 5503 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) = {67,823,1087,1153,2311,5503,15493} := by decide +kernel
  have hroots : smallAt (insert 5503 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) 6514 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 5503 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) (lo := 5504) (children := ∅) (hi := 6513) (m := 548031063958697700021171380224)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node18 : Closed (insert 5503 (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 5504 := by
  have hfree : free (insert 5503 (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) = {67,823,1087,1153,4621,5503,15493} := by decide +kernel
  have hroots : smallAt (insert 5503 (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 7257 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 5503 (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) (lo := 5504) (children := ∅) (hi := 7256) (m := 1095824987690671601816457355264)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node17 : Closed (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) 4622 := by
  have hfree : free (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) = {43,67,823,1087,1153,4621,15493} := by decide +kernel
  have hroots : smallAt (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) 6822 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 4621 (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) (lo := 4622) (children := {5503}) (hi := 6821) (m := 8562688437343063579521654784)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node18

set_option maxHeartbeats 0 in
private theorem node16 : Closed (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) 2312 := by
  have hfree : free (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) = {43,67,823,1087,1153,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) 6320 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) (lo := 2312) (children := {4621,5503}) (hi := 6319) (m := 4282270716013810848793452544)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact node17
    · exact node19

set_option maxHeartbeats 0 in
private theorem node15 : Closed (insert 8191 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 8192 := by
  have hfree : free (insert 8191 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) = {43,823,1087,1153,2143,2311,8191,15493} := by decide +kernel
  have hroots : smallAt (insert 8191 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 8390 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 8191 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) (lo := 8192) (children := ∅) (hi := 8389) (m := 1121911018342157226144285744111616)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node14 : Closed (insert 8191 (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) 8192 := by
  have hfree : free (insert 8191 (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) = {823,1087,1153,2143,2311,5503,8191,15493} := by decide +kernel
  have hroots : smallAt (insert 8191 (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) 9343 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 8191 (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) (lo := 8192) (children := ∅) (hi := 9342) (m := 143578519393881191057488475577819136)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node13 : Closed (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 5504 := by
  have hfree : free (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) = {823,1087,1153,2143,2311,5503,15493} := by decide +kernel
  have hroots : smallAt (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 8192 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 5503 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) (lo := 5504) (children := {8191}) (hi := 8191) (m := 17528814478559539867841347280896)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node14

set_option maxHeartbeats 0 in
private theorem node12 : Closed (insert 9241 (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) 9242 := by
  have hfree : free (insert 9241 (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) = {43,823,1087,1153,2143,8191,9241,15493} := by decide +kernel
  have hroots : smallAt (insert 9241 (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) 9975 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 9241 (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))))) (lo := 9242) (children := ∅) (hi := 9974) (m := 4486187676546895251752204483485696)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node11 : Closed (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) 8192 := by
  have hfree : free (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) = {43,823,1087,1153,2143,4621,8191,15493} := by decide +kernel
  have hroots : smallAt (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) 9844 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 8191 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) (lo := 8192) (children := {9241}) (hi := 9843) (m := 2243336571077069901346925323902976)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node12

set_option maxHeartbeats 0 in
private theorem node10 : Closed (insert 9241 (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))))) 9242 := by
  have hfree : free (insert 9241 (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))))) = {823,1087,1153,2143,5503,8191,9241,15493} := by decide +kernel
  have hroots : smallAt (insert 9241 (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))))) 12160 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 9241 (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))))) (lo := 9242) (children := ∅) (hi := 12159) (m := 574127692652036385357962355177250816)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp at hq

set_option maxHeartbeats 0 in
private theorem node9 : Closed (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) 8192 := by
  have hfree : free (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) = {823,1087,1153,2143,4621,5503,8191,15493} := by decide +kernel
  have hroots : smallAt (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) 11552 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 8191 (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))))) (lo := 8192) (children := {9241}) (hi := 11551) (m := 287094910479932922490979768777629696)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node10

set_option maxHeartbeats 0 in
private theorem node8 : Closed (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) 5504 := by
  have hfree : free (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) = {823,1087,1153,2143,4621,5503,15493} := by decide +kernel
  have hroots : smallAt (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) 9091 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 5503 (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))))) (lo := 5504) (children := {8191}) (hi := 9090) (m := 35050044009270287204368180781056)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node9

set_option maxHeartbeats 0 in
private theorem node7 : Closed (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 4622 := by
  have hfree : free (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) = {43,823,1087,1153,2143,4621,15493} := by decide +kernel
  have hroots : smallAt (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) 8192 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 4621 (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))))) (lo := 4622) (children := {5503,8191}) (hi := 8191) (m := 273878228675017690312162779136)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact node8
    · exact node11

set_option maxHeartbeats 0 in
private theorem node6 : Closed (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) 2312 := by
  have hfree : free (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) = {43,823,1087,1153,2143,2311,15493} := by decide +kernel
  have hroots : smallAt (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) 8192 = {78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2311 (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))))) (lo := 2312) (children := {4621,5503,8191}) (hi := 8191) (m := 136968748424143233566632370176)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact node7
    · exact node13
    · exact node15

set_option maxHeartbeats 0 in
private theorem node5 : Closed (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) 2144 := by
  have hfree : free (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) = {43,823,1087,1153,2143,15493} := by decide +kernel
  have hroots : smallAt (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) 5363 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 2143 (insert 1153 (insert 1087 (insert 823 (insert 577 core)))))) (lo := 2144) (children := {2311}) (hi := 5362) (m := 59268173268776821101961216)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    have eq := Finset.mem_singleton.mp hq
    subst q
    exact node6

set_option maxHeartbeats 0 in
private theorem node4 : Closed (insert 1153 (insert 1087 (insert 823 (insert 577 core)))) 1154 := by
  have hfree : free (insert 1153 (insert 1087 (insert 823 (insert 577 core)))) = {43,67,823,1087,1153,15493} := by decide +kernel
  have hroots : smallAt (insert 1153 (insert 1087 (insert 823 (insert 577 core)))) 4314 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1153 (insert 1087 (insert 823 (insert 577 core))))) (lo := 1154) (children := {2143,2311}) (hi := 4313) (m := 1852994684558118065250304)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact node5
    · exact node16

set_option maxHeartbeats 0 in
private theorem node3 : Closed (insert 1087 (insert 823 (insert 577 core))) 1088 := by
  have hfree : free (insert 1087 (insert 823 (insert 577 core))) = {43,67,577,823,1087,15493} := by decide +kernel
  have hroots : smallAt (insert 1087 (insert 823 (insert 577 core))) 3144 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 1087 (insert 823 (insert 577 core)))) (lo := 1088) (children := {1153,2143,2311}) (hi := 3143) (m := 927300895915033932046336)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact node4
    · exact node20
    · exact node23

set_option maxHeartbeats 0 in
private theorem node2 : Closed (insert 823 (insert 577 core)) 824 := by
  have hfree : free (insert 823 (insert 577 core)) = {43,67,577,823,15493} := by decide +kernel
  have hroots : smallAt (insert 823 (insert 577 core)) 2312 = {8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 823 (insert 577 core))) (lo := 824) (children := {1087,1153,2143,2311}) (hi := 2311) (m := 853082700933793865728)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact node3
    · exact node24
    · exact node28
    · exact node30

set_option maxHeartbeats 0 in
private theorem node1 : Closed (insert 577 core) 578 := by
  have hfree : free (insert 577 core) = {43,67,103,577,15493} := by decide +kernel
  have hroots : smallAt (insert 577 core) 1806 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := (insert 577 core)) (lo := 578) (children := {823,1087,1153}) (hi := 1805) (m := 106764906678226935808)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact node2
    · exact node31
    · exact node39

set_option maxHeartbeats 0 in
private theorem node0 : Closed core 3 := by
  have hfree : free core = {43,67,103,15493} := by decide +kernel
  have hroots : smallAt core 1088 = {2311,8191,78607,131071,524287,1114111,2367487,2672671} := by decide +kernel
  refine close_node (W := core) (lo := 3) (children := {577,823,1087}) (hi := 1087) (m := 185034500308885504)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) ?_
  · unfold capNum capDen
    rw [hfree, hroots]
    decide +kernel
  · unfold domain
    rw [hfree]
    decide
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact node1
    · exact node41
    · exact node43

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem abundance_floor {a e : ℕ} {P : Finset ℕ}
    (ha : 128 ≤ a) (he : 128 ≤ e) (hp : ∀ p∈P, p.Prime)
    (E : (2^a+1)*(1+17^e)*(∏ p∈P,(p+1)) = 2^(a+1)*17^e*(∏ p∈P,p)) :
    need ≤ ∏ p∈P, gain p := by
  let A : ℚ := 2^a
  let B : ℚ := 17^e
  let D : ℚ := ∏ p∈P,(p:ℚ)
  have apos : 0<A := by dsimp [A]; positivity
  have bpos : 0<B := by dsimp [B]; positivity
  have dpos : 0<D := Finset.prod_pos fun p hp' => by exact_mod_cast (hp p hp').pos
  have pp : ∏ p∈P, gain p = (∏ p∈P,((p:ℚ)+1))/D := by
    dsimp [D]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp'
    have pr : (0:ℚ)<p := by exact_mod_cast (hp p hp').pos
    unfold gain
    field_simp
  have er : (A+1)*(1+B)*(∏ p∈P,((p:ℚ)+1)) = 2*A*B*D := by
    simpa only [A,B,D,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun x : ℕ => (x:ℚ)) E
  have balance : (1+1/A)*(1+1/B)*(∏ p∈P,gain p) = 2 := by
    rw [pp]
    calc
      (1+1/A)*(1+1/B)*((∏ p∈P,((p:ℚ)+1))/D)
          = ((A+1)*(1+B)*(∏ p∈P,((p:ℚ)+1)))/(A*B*D) := by field_simp; ring
      _ = 2 := by rw [er]; apply (div_eq_iff (by positivity)).2; ring
  let L : ℚ := (2:ℚ)^128
  have lpos : 0<L := by dsimp [L]; positivity
  have la : L ≤ A := pow_le_pow_right₀ (by norm_num) ha
  have lb : L ≤ B :=
    (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by norm_num : (2:ℚ)≤17) 128).trans
      (pow_le_pow_right₀ (by norm_num) he)
  have x : 1+1/A ≤ 1+1/L := by
    simpa only [add_comm] using add_le_add_left (one_div_le_one_div_of_le lpos la) 1
  have y : 1+1/B ≤ 1+1/L := by
    simpa only [add_comm] using add_le_add_left (one_div_le_one_div_of_le lpos lb) 1
  have cmp : (1+1/A)*(1+1/B) ≤ (1+1/L)^2 := by
    rw [pow_two]
    exact mul_le_mul x y (by positivity) (by positivity)
  unfold need
  change 2 / (1+1/L)^2 ≤ _
  apply (div_le_iff₀ (by positivity)).2
  calc
    2 = (1+1/A)*(1+1/B)*(∏ p∈P,gain p) := balance.symm
    _ ≤ (1+1/L)^2*(∏ p∈P,gain p) := mul_le_mul_of_nonneg_right cmp
      (Finset.prod_nonneg fun p _ => by unfold gain; positivity)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem force271 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : n.factorization 17 % 256 = 0) (ha : 128 ≤ padicValNat 2 n)
    (hcoreN : ∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n)
    (hlarge : 15493 ∣ n) (h487 : ¬487 ∣ n) : 271 ∣ n := by
  classical
  by_contra h271
  have pr := (by decide : Nat.Prime 17)
  have expos := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp ((rep 17).mpr rfl).2.2
  have expLarge : 128 ≤ n.factorization 17 := by omega
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨pr,hzn,hn.2.ne'⟩) (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ))
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa using h17⟩
  have hd (p : ℕ) (hp : p∈P) : p∣n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have pp : ∀ q ∈ core, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 := by
    intro q hq
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have sub : core ⊆ P := by
    intro q hq
    obtain ⟨prq,h2,h17⟩ := pp q hq
    apply hm q prq h2 h17
    by_cases e : q=15493
    · simpa [e] using hlarge
    have core_sub : ∀ x∈core, x ≠ 15493 → x ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ) := by decide
    exact hcoreN q (core_sub q hq e)
  have h11 : 11 ∈ P := sub (by decide)
  have hK : ∀ r : ℕ, r.Prime → r ∣ 17^n.factorization 17 → r ∈ ({17}:Finset ℕ) :=
    fun r hr h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr pr).mp (hr.dvd_of_dvd_pow h))
  obtain ⟨supp,_,unique,_,_,square,_,_⟩ := facts hP hK E
  have ha' : 128 ≤ n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two] using ha
  have ledger : Ledger P := by
    refine ⟨hP,?_,?_,?_,?_,?_,abundance_floor ha' expLarge (fun q hq => (hP q hq).1) E⟩
    · intro q hq
      exact ⟨by simpa using (Finset.mem_filter.mp hq).2,
        fun eq => h271 (eq ▸ hd q hq),fun eq => h487 (eq ▸ hd q hq)⟩
    · intro q hq h3 h11'
      have n0 : q%3≠0 := by
        intro e
        have d : 3∣q := Nat.dvd_of_mod_eq_zero e
        exact h3 (((Nat.prime_dvd_prime_iff_eq (by decide) (hP q hq).1).mp d).symm)
      have n2 : q%3≠2 := by
        intro e
        apply h11'
        exact unique 3 (by decide) (by decide) (by decide) q hq 11 h11 (by omega) (by decide)
      omega
    · exact fun q hq r hr h2 h17 h => supp r hr h2 (by simpa using h17) q hq h
    · exact fun q hq q' hq' r hr h2 h17 h h' =>
        unique r hr h2 (by simpa using h17) q hq q' hq' h h'
    · intro q hq r hr h2 h17
      simpa only [pow_two] using square r hr h2 (by simpa using h17) q hq
  exact node0 P ledger sub (fun q hq => by
    have prq := hP q (Finset.mem_sdiff.mp hq).1
    have := prq.1.two_le
    omega)

end OMA.RepeatedSeventeenPrefix

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1.H1 := by
  intro n hn rep he _ _ hcore h15493 h487 ha h271
  exact h271 (OMA.RepeatedSeventeenPrefix.force271 hn rep he ha hcore h15493 h487)
