/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Examples
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The maximum `optEV` and the exchange scale

`optimum_attained` shows that for every real `p` the supremum `optEV p f S` is a maximum: `explainedVar p G f` depends only
on which inputs end at the same sink, so it takes finitely many values. The lemmas on `exchangeScale` are for `0 < p < 1`:
its value in terms of the scale `J` of `exists_relaxed`, and the choice of a number `S` for which a given ratio is close to
`κ`.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

/-! ## The maximum -/

theorem optimum_attained (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (S : ℕ) :
    IsGreatest {v | ∃ G : DecisionGraph n, G.size ≤ S ∧ explainedVar p G f = v} (optEV p f S) := by
  classical
  have hfin : {v | ∃ G : DecisionGraph n, G.size ≤ S ∧ explainedVar p G f = v}.Finite := by
    let val : Set ((Fin n → Bool) × (Fin n → Bool)) → ℝ := fun R => bitVar p fun x =>
      (∑ y with (y, x) ∈ R, bitProb p y * f y) / ∑ y with (y, x) ∈ R, bitProb p y
    refine (Set.finite_range val).subset ?_
    rintro _ ⟨G, -, rfl⟩
    refine ⟨{z | G.final z.1 = G.final z.2}, ?_⟩
    simp only [val, explainedVar, Set.mem_ofPred_eq]
    rfl
  have hne : {v | ∃ G : DecisionGraph n, G.size ≤ S ∧ explainedVar p G f = v}.Nonempty :=
    ⟨_, noTest n, Nat.zero_le S, rfl⟩
  exact ⟨hne.csSup_mem hfin, fun v hv => le_csSup hfin.bddAbove hv⟩

/-! ## The scale -/

theorem kappa_pow : kappa ^ 3 = 64 / 243 := by
  rw [kappa, div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((5 : ℝ) / 3)), ← Real.rpow_mul (by norm_num),
    show (5 : ℝ) / 3 * (3 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

theorem kappa_pos : 0 < kappa := by unfold kappa; positivity

theorem rpow_third_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem rpow_two_thirds_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- Passes from the scale `J` of `exists_relaxed` to the exchange scale. -/
theorem kappa_mul_scale {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w : ℝ) (S : ℕ) :
    kappa * exchangeScale p w S = w ^ 2 * (((8 * (p * (1 - p)) * S / 3) ^ ((1 : ℝ) / 3)) ^ 2 / 3) := by
  have hs : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  have key : kappa * (p * (1 - p) * ((S : ℝ) / √(p * (1 - p))) ^ ((2 : ℝ) / 3)) =
      ((8 * (p * (1 - p)) * S / 3) ^ ((1 : ℝ) / 3)) ^ 2 / 3 := by
    have hk := kappa_pos
    refine (pow_left_inj₀ (by positivity) (by positivity) three_ne_zero).1 ?_
    · rw [mul_pow, mul_pow, kappa_pow, rpow_two_thirds_pow (by positivity), div_pow, div_pow, Real.sq_sqrt hs.le,
        ← pow_mul, mul_comm 2 3, pow_mul, rpow_third_pow (by positivity)]
      field_simp
      ring
  rw [← key, exchangeScale]
  ring

theorem exchangeScale_pos {p w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hw : 0 < w) {S : ℕ} (hS : 1 ≤ S) :
    0 < exchangeScale p w S := by
  have hs : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold exchangeScale
  positivity

/-- Lets a graph that is at least nearly as good as `κ` at the scale `M` be compared with a scale `S ≥ M` at which its ratio
is close to `κ` from below. -/
theorem exists_scale {p w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hw : 0 < w) {M : ℕ} (hM : 1 ≤ M) {V η : ℝ}
    (hη : 1 / (M : ℝ) ≤ η) (hV : (1 - η) * kappa * exchangeScale p w M ≤ V) :
    ∃ S, M ≤ S ∧ (1 - η) * kappa ≤ V / exchangeScale p w S ∧ V / exchangeScale p w S ≤ kappa := by
  classical
  have hs : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hex : ∃ S, M ≤ S ∧ V ≤ kappa * exchangeScale p w S := by
    have ht : Tendsto (fun S : ℕ => kappa * exchangeScale p w S) atTop atTop := by
      unfold exchangeScale
      refine Tendsto.const_mul_atTop kappa_pos (Tendsto.const_mul_atTop (by positivity) ?_)
      exact (tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (Real.sqrt_pos.2 hs))
    obtain ⟨S, h1, h2⟩ := ((eventually_ge_atTop M).and (ht.eventually_ge_atTop V)).exists
    exact ⟨S, h1, h2⟩
  obtain ⟨hS, hVS⟩ := Nat.find_spec hex
  set S := Nat.find hex with hSdef
  have hpos : 0 < exchangeScale p w S := exchangeScale_pos hp hp1 hw (hM.trans hS)
  refine ⟨S, hS, ?_, by rwa [div_le_iff₀ hpos]⟩
  rw [le_div_iff₀ hpos]
  rcases hS.eq_or_lt with h | h
  · rwa [← h]
  · have h1 : ¬ (M ≤ S - 1 ∧ V ≤ kappa * exchangeScale p w (S - 1)) := Nat.find_min hex (by omega)
    have h2 : kappa * exchangeScale p w (S - 1) < V := by
      by_contra hcon
      exact h1 ⟨by omega, not_lt.1 hcon⟩
    refine le_trans ?_ h2.le
    have hS0 : (0 : ℝ) < S := hM0.trans_le (by exact_mod_cast hS)
    have hSM : 1 / (S : ℝ) ≤ 1 / M := one_div_le_one_div_of_le hM0 (by exact_mod_cast hS)
    have hS1 : 1 / (S : ℝ) ≤ 1 := by
      rw [div_le_one hS0]; exact_mod_cast hM.trans hS
    have h3 : (1 - 1 / (S : ℝ)) * exchangeScale p w S ≤ exchangeScale p w (S - 1) := by
      have e : ((S - 1 : ℕ) : ℝ) / √(p * (1 - p)) = (1 - 1 / (S : ℝ)) * (S / √(p * (1 - p))) := by
        rw [Nat.cast_sub (hM.trans hS)]; push_cast; field_simp
      have h4 : (1 - 1 / (S : ℝ)) ≤ (1 - 1 / (S : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.self_le_rpow_of_le_one (by linarith) (by linarith [one_div_pos.2 hS0]) (by norm_num)
      rw [exchangeScale, exchangeScale, e, Real.mul_rpow (by linarith) (by positivity)]
      have := mul_le_mul_of_nonneg_right h4
        (show 0 ≤ w ^ 2 * (p * (1 - p)) * ((S : ℝ) / √(p * (1 - p))) ^ ((2 : ℝ) / 3) by positivity)
      linarith
    have h5 : (1 - η) * exchangeScale p w S ≤ (1 - 1 / (S : ℝ)) * exchangeScale p w S :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have := mul_le_mul_of_nonneg_left (h5.trans h3) kappa_pos.le
    linarith

end SharpLawExactWorthNodeDecision
