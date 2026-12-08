import Target
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open scoped BigOperators Topology
open Filter
open PtaszynskiKurtosisUpper

private theorem pow_rpow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (q : ℝ) :
    (x ^ n) ^ q = x ^ ((n : ℝ) * q) :=
  (Real.rpow_natCast_mul hx n q).symm

private theorem rpow_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (q : ℝ) (n : ℕ) :
    (x ^ q) ^ n = x ^ (q * (n : ℝ)) :=
  (Real.rpow_mul_natCast hx q n).symm

/-- Bound the next power sum by the current one times any upper bound on the entries. -/
private theorem next_moment_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : ∀ i, p i ≤ t) (j : ℕ) :
    (∑ i, p i ^ (j + 1)) ≤ (∑ i, p i ^ j) * t := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (ht i) (pow_nonneg (hp i) _)

private theorem lower_endpoint_pos {x : ℝ} (hx : 0 < x) (h₁ : x < 1) :
    0 < 1 - 15 * x ^ 2 + 20 * x ^ 2 - 6 * (x ^ 2) ^ (4 / 3 : ℝ) / x := by
  let t := x ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have ht₃ : t ^ 3 = x := by
    dsimp [t]
    rw [rpow_pow_of_nonneg hx.le]
    norm_num
  have ht₈ : (x ^ 2) ^ (4 / 3 : ℝ) = t ^ 8 := by
    dsimp [t]
    rw [pow_rpow_of_nonneg hx.le, rpow_pow_of_nonneg hx.le]
    norm_num
  have ht₁ : t < 1 := by
    have h := Real.rpow_lt_rpow hx.le h₁ (by norm_num : (0 : ℝ) < 1 / 3)
    simpa [t] using h
  have hdiv : t ^ 8 / x = t ^ 5 := by
    rw [← ht₃]
    field_simp
  rw [ht₈, mul_div_assoc, hdiv, ← ht₃]
  calc
    _ = (1 - t) ^ 2 * (1 + 2 * t + 3 * t ^ 2 + 4 * t ^ 3 + 5 * t ^ 4) := by ring
    _ > 0 := mul_pos (pow_pos (sub_pos.mpr ht₁) _) (by positivity)

private theorem upper_endpoint_pos {x : ℝ} (hx : 0 < x) (h₁ : x < 1) :
    0 < 1 - 15 * x ^ 2 + 20 * Real.sqrt x ^ 3 -
      6 * (Real.sqrt x ^ 3) ^ (4 / 3 : ℝ) / x := by
  let t := Real.sqrt x
  have ht : 0 < t := Real.sqrt_pos.mpr hx
  have ht₂ : t ^ 2 = x := Real.sq_sqrt hx.le
  have ht₁ : t < 1 := by
    simpa [t] using (Real.sqrt_lt_sqrt hx.le h₁)
  change 0 < 1 - 15 * x ^ 2 + 20 * t ^ 3 - 6 * (t ^ 3) ^ (4 / 3 : ℝ) / x
  have ht₄ : (t ^ 3) ^ (4 / 3 : ℝ) = t ^ 4 := by
    rw [pow_rpow_of_nonneg ht.le, ← Real.rpow_natCast]
    congr 1
    norm_num
  have hdiv : t ^ 4 / x = t ^ 2 := by
    rw [← ht₂]
    field_simp
  rw [ht₄, mul_div_assoc, hdiv, ← ht₂]
  calc
    _ = (1 - t) * (15 * t * (t - 1 / 6) ^ 2 + 7 * t / 12 + 1) := by ring
    _ > 0 := mul_pos (sub_pos.mpr ht₁) (by positivity)

private theorem moment_gap_pos {x y z : ℝ} (hx : 0 < x) (h₁ : x < 1)
    (hxy : x ^ 2 ≤ y) (hy : y ≤ Real.sqrt x ^ 3) (hz : z ≤ y ^ (4 / 3 : ℝ)) :
    0 < 1 - 15 * x ^ 2 + 20 * y - 6 * z / x := by
  let gap := fun v : ℝ => 1 - 15 * x ^ 2 + 20 * v - 6 * v ^ (4 / 3 : ℝ) / x
  have hlinear : ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun v : ℝ => 1 - 15 * x ^ 2 + 20 * v) := by
    refine ⟨convex_Ici _, ?_⟩
    intro a ha b hb c d hc hd hcd
    simp only [smul_eq_mul]
    linarith only [congrArg (fun r : ℝ => (1 - 15 * x ^ 2) * r) hcd]
  have hpower := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4 / 3)).smul
    (c := 6 / x) (by positivity : 0 ≤ 6 / x)
  have hconcave : ConcaveOn ℝ (Set.Ici 0) gap := by
    convert hlinear.sub hpower using 1
    ext v
    simp only [gap, Pi.sub_apply, smul_eq_mul]
    ring
  have hmin := hconcave.min_le_of_mem_Icc
    (show x ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg x)
    (show Real.sqrt x ^ 3 ∈ Set.Ici (0 : ℝ) from pow_nonneg (Real.sqrt_nonneg x) _)
    (show y ∈ Set.Icc (x ^ 2) (Real.sqrt x ^ 3) from ⟨hxy, hy⟩)
  have hgap : 0 < gap y := lt_of_lt_of_le
    (lt_min (lower_endpoint_pos hx h₁) (upper_endpoint_pos hx h₁)) hmin
  have hzdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 6)) hx.le
  dsimp [gap] at hgap
  linarith

private theorem normalized_strict_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    15 * (∑ i, p i ^ 2) ^ 2 - 20 * (∑ i, p i ^ 3) +
        6 * (∑ i, p i ^ 4) / (∑ i, p i ^ 2) < 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let x := ∑ i, p i ^ 2
  let y := ∑ i, p i ^ 3
  let z := ∑ i, p i ^ 4
  have hx : 0 < x :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, pow_pos (hp i₀) _⟩
  have hp₁ (i : Fin n) : p i < 1 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h : i₀ = i
      · exact ⟨i₁, by rw [← h]; intro e; have := congrArg Fin.val e; norm_num [i₀, i₁] at this⟩
      · exact ⟨i₀, h⟩
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
    have hpos : 0 < ∑ j ∈ Finset.univ.erase i, p j :=
      Finset.sum_pos' (fun j _ => (hp j).le) ⟨j, hj_mem, hp j⟩
    have heq := Finset.sum_erase_add (f := p) Finset.univ (Finset.mem_univ i)
    linarith
  have hx₁ : x < 1 := by
    rw [← hsum]
    exact Finset.sum_lt_sum
      (fun i _ => by
        simpa [pow_two] using (mul_lt_of_lt_one_right (hp i) (hp₁ i)).le)
      ⟨i₀, Finset.mem_univ _, by simpa [pow_two] using mul_lt_of_lt_one_right (hp i₀) (hp₁ i₀)⟩
  have hxy : x ^ 2 ≤ y := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => p i ^ 2) (f := p) (g := fun i => p i ^ 3)
      (fun i _ => (hp i).le) (fun i _ => pow_nonneg (hp i).le _)
      (fun i _ => by ring_nf; rfl)
    simpa only [x, y, hsum, one_mul] using h
  have hysqrt : y ≤ Real.sqrt x ^ 3 := by
    have h := next_moment_le p (fun i => (hp i).le)
      (fun i => Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i))) 2
    change y ≤ x * Real.sqrt x at h
    simpa only [pow_succ (Real.sqrt x) 2, Real.sq_sqrt hx.le] using h
  have hy : 0 ≤ y := (sq_nonneg x).trans hxy
  let t := y ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hy _
  have ht₃ : t ^ 3 = y := by
    dsimp [t]
    rw [rpow_pow_of_nonneg hy]
    norm_num
  have hz : z ≤ y ^ (4 / 3 : ℝ) := by
    have h := next_moment_le p (fun i => (hp i).le) (t := t)
      (fun i => by
        apply (pow_le_pow_iff_left₀ (hp i).le ht (by decide : 3 ≠ 0)).mp
        rw [ht₃]
        exact Finset.single_le_sum (fun j _ => pow_nonneg (hp j).le _) (Finset.mem_univ i)) 3
    change z ≤ y * t at h
    calc
      z ≤ y * t := h
      _ = y ^ (4 / 3 : ℝ) := by
        dsimp [t]
        calc
          y * y ^ (1 / 3 : ℝ) = y ^ (1 : ℝ) * y ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = y ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_add' hy (by norm_num : (1 : ℝ) + 1 / 3 ≠ 0)]
            norm_num
  change 15 * x ^ 2 - 20 * y + 6 * z / x < 1
  linarith only [moment_gap_pos hx hx₁ hxy hysqrt hz]

private theorem strict_bound {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ) (hk : ∀ i, 0 < k i) :
    kurtosis k < 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have h₁ : 0 < inverseRateSum k 1 :=
    Finset.sum_pos' (fun i _ => (pow_pos (inv_pos.mpr (hk i)) 1).le)
      ⟨i₀, Finset.mem_univ _, pow_pos (inv_pos.mpr (hk i₀)) 1⟩
  have h₂ : 0 < inverseRateSum k 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg ((k i)⁻¹))
      ⟨i₀, Finset.mem_univ _, pow_pos (inv_pos.mpr (hk i₀)) 2⟩
  let p := fun i => (k i)⁻¹ / inverseRateSum k 1
  have hp : ∀ i, 0 < p i := fun i => div_pos (inv_pos.mpr (hk i)) h₁
  have hsum : ∑ i, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    have h : (∑ i, (k i)⁻¹) = inverseRateSum k 1 := by simp [inverseRateSum]
    rw [h, div_self h₁.ne']
  have hm (j : ℕ) : (∑ i, p i ^ j) = inverseRateSum k j / inverseRateSum k 1 ^ j := by
    simp only [p, div_pow, ← Finset.sum_div, inverseRateSum]
  have heq : kurtosis k =
      15 * (∑ i, p i ^ 2) ^ 2 - 20 * (∑ i, p i ^ 3) +
        6 * (∑ i, p i ^ 4) / (∑ i, p i ^ 2) := by
    rw [hm 2, hm 3, hm 4]
    unfold kurtosis
    dsimp
    field_simp [h₁.ne', h₂.ne']
  rw [heq]
  exact normalized_strict_bound hn p hp hsum

private theorem fixed_size_supremum {n : ℕ} (hn : 2 ≤ n) :
    IsLUB {s : ℝ | ∃ k : Fin n → ℝ, (∀ i, 0 < k i) ∧ s = kurtosis k} 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let weights := fun (a : ℝ) (i : Fin n) => if i = i₀ then 1 else a
  let rates := fun (a : ℝ) i => (weights a i)⁻¹
  let values := fun (a : ℝ) => kurtosis (rates a)
  have hmoment (j : ℕ) (a : ℝ) : inverseRateSum (rates a) j = ∑ i, weights a i ^ j := by
    simp only [inverseRateSum, rates, inv_inv]
  have hzero (j : ℕ) (hj : j ≠ 0) : inverseRateSum (rates 0) j = 1 := by
    rw [hmoment]
    simp [weights, apply_ite (fun r : ℝ => r ^ j), zero_pow hj]
  have hcont (j : ℕ) : Continuous (fun a => inverseRateSum (rates a) j) := by
    simp only [hmoment]
    apply continuous_finsetSum _ fun i _ => Continuous.pow ?_ _
    by_cases h : i = i₀
    · simpa only [weights, ite_eq_left h] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
    · simpa only [weights, ite_eq_right h] using continuous_id'
  have hvalues : ContinuousAt values 0 := by
    have h₁ : inverseRateSum (rates 0) 1 ≠ 0 := by simp [hzero]
    have h₂ : inverseRateSum (rates 0) 2 ≠ 0 := by simp [hzero]
    unfold values kurtosis
    dsimp
    have hfirst := (continuousAt_const (x := (0 : ℝ)) (y := (15 : ℝ))).mul ((hcont 2).continuousAt.pow 2)
    have hsecond := (continuousAt_const (x := (0 : ℝ)) (y := (20 : ℝ))).mul (hcont 3).continuousAt
    have hthird := (continuousAt_const (x := (0 : ℝ)) (y := (6 : ℝ))).mul (hcont 4).continuousAt
    exact ((hfirst.div ((hcont 1).continuousAt.pow 4) (pow_ne_zero _ h₁)).sub
      (hsecond.div ((hcont 1).continuousAt.pow 3) (pow_ne_zero _ h₁))).add
      (hthird.div (((hcont 1).continuousAt.pow 2).mul (hcont 2).continuousAt)
        (mul_ne_zero (pow_ne_zero _ h₁) h₂))
  have hvalue₀ : values 0 = 1 := by
    norm_num [values, kurtosis, hzero]
  let a := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun m => values (a m)) atTop (𝓝 1) :=
    hvalue₀ ▸ hvalues.tendsto.comp ha
  refine ⟨?_, ?_⟩
  · rintro s ⟨k, hk, rfl⟩
    exact (strict_bound hn k hk).le
  · intro b hb
    apply le_of_tendsto hlim
    have hrates (m : ℕ) (i : Fin n) : 0 < rates (a m) i := by
      apply inv_pos.mpr
      by_cases h : i = i₀
      · simp [weights, h]
      · simp [weights, h, a]
        positivity
    exact Eventually.of_forall fun m => hb ⟨rates (a m), hrates m, rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact ⟨strict_bound hn, fixed_size_supremum hn⟩
