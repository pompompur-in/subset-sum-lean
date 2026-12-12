import Submission.Fast.Filter.Cert
import Submission.Fast.Filter.Step

/-!
# The filtering moment bound on the finite circle

With the step densities `F = Fl ∘ arc`, `G = Gl ∘ arc` on `ZMod P`,
  `avg_x 4 cos²(π x/P) · Q(x)^{-10} ≤ 1.31 · ((P+512)/P) · ((P+512)²/(P(P-512)))^10`.
-/

open Finset Real

namespace SS.Fast.Filter

/-- Pure algebra behind the pointwise bound. -/
theorem point_alg (Mx C Sf Sg S A cF cG P N : ℝ) (hMx0 : 0 ≤ Mx) (hMx : Mx ≤ 4 * C ^ 2)
    (hSf : 0 < Sf) (hSg : 0 < Sg) (hS : 0 < S) (hA : 0 < A) (hcF : 0 < cF) (hcG : 0 < cG)
    (hP : 512 < P)
    (hcert : 4 * C ^ 2 * (Sf * Sg) ^ 10 * 2 ^ 40 ≤ N * 512 ^ 11 * S ^ 10)
    (hAS : (P - 512) * S ≤ 512 * A) (hF : 512 * (P * cF) ≤ (P + 512) * Sf)
    (hG : 512 * (P * cG) ≤ (P + 512) * Sg) :
    Mx * (A / (P * cF * cG))⁻¹ ^ 10 ≤ N * 512 / 2 ^ 40 * ((P + 512) ^ 2 / (P * (P - 512))) ^ 10 := by
  have hP0 : 0 < P := by linarith
  have hPm : 0 < P - 512 := by linarith
  set K := (P + 512) ^ 2 / (512 * P * (P - 512)) with hK
  have hK0 : 0 < K := by positivity
  set R := Sf * Sg * K / S with hR
  have hR0 : 0 < R := by positivity
  have hcF' : cF ≤ (P + 512) * Sf / (512 * P) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hcG' : cG ≤ (P + 512) * Sg / (512 * P) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have step1 : (A / (P * cF * cG))⁻¹ ≤ R := by
    rw [inv_div, div_le_iff₀ hA]
    have e1 : P * cF * cG ≤ P * ((P + 512) * Sf / (512 * P)) * ((P + 512) * Sg / (512 * P)) := by
      have := mul_le_mul hcF' hcG' hcG.le (by positivity)
      have := mul_le_mul_of_nonneg_left this hP0.le
      linarith [mul_assoc P cF cG]
    have e2 : P * ((P + 512) * Sf / (512 * P)) * ((P + 512) * Sg / (512 * P)) =
        R * ((P - 512) * S / 512) := by
      rw [hR, hK]; field_simp
    have e3 : R * ((P - 512) * S / 512) ≤ R * A := by
      apply mul_le_mul_of_nonneg_left _ hR0.le
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hX0 : 0 ≤ (A / (P * cF * cG))⁻¹ := by positivity
  have step2 : Mx * (A / (P * cF * cG))⁻¹ ^ 10 ≤ 4 * C ^ 2 * R ^ 10 :=
    mul_le_mul hMx (pow_le_pow_left₀ hX0 step1 10) (by positivity) (by positivity)
  have step3 : 4 * C ^ 2 * R ^ 10 = 4 * C ^ 2 * (Sf * Sg) ^ 10 * 2 ^ 40 * (K ^ 10 / (S ^ 10 * 2 ^ 40)) := by
    rw [hR]; field_simp
  have step4 : 4 * C ^ 2 * (Sf * Sg) ^ 10 * 2 ^ 40 * (K ^ 10 / (S ^ 10 * 2 ^ 40)) ≤
      N * 512 ^ 11 * S ^ 10 * (K ^ 10 / (S ^ 10 * 2 ^ 40)) :=
    mul_le_mul_of_nonneg_right hcert (by positivity)
  have step5 : N * 512 ^ 11 * S ^ 10 * (K ^ 10 / (S ^ 10 * 2 ^ 40)) =
      N * 512 / 2 ^ 40 * ((P + 512) ^ 2 / (P * (P - 512))) ^ 10 := by
    rw [hK]; field_simp
  linarith

variable {P : ℕ} [NeZero P]

/-- Arc values as reals. -/
def Fv (b : ℕ) : ℝ := (Fl.getD b 0 : ℝ)
def Gv (b : ℕ) : ℝ := (Gl.getD b 0 : ℝ)
/-- The step densities on the finite circle. -/
def Fst (y : ZMod P) : ℝ := Fv (arc 512 y)
def Gst (y : ZMod P) : ℝ := Gv (arc 512 y)

theorem Fv_pos (b : ℕ) (hb : b < 512) : 0 < Fv b := by unfold Fv; exact_mod_cast Fl_pos b hb
theorem Gv_pos (b : ℕ) (hb : b < 512) : 0 < Gv b := by unfold Gv; exact_mod_cast Gl_pos b hb
theorem Fv_nonneg (b : ℕ) : 0 ≤ Fv b := by unfold Fv; positivity
theorem Gv_nonneg (b : ℕ) : 0 ≤ Gv b := by unfold Gv; positivity

theorem Fst_pos (y : ZMod P) : 0 < Fst y := Fv_pos _ (arc_lt 512 (by norm_num) y)
theorem Gst_pos (y : ZMod P) : 0 < Gst y := Gv_pos _ (arc_lt 512 (by norm_num) y)

theorem SF_real : (SF : ℝ) = ∑ b ∈ range 512, Fv b := by rw [SF_eq]; push_cast; rfl
theorem SG_real : (SG : ℝ) = ∑ b ∈ range 512, Gv b := by rw [SG_eq]; push_cast; rfl

theorem sumF_le : 512 * (P * cavg (Fst (P := P))) ≤ (P + 512) * SF := by
  have := sum_step_le (P := P) 512 (by norm_num) Fv Fv_nonneg
  rw [SF_real]; unfold cavg Fst
  rw [mul_div_cancel₀ _ cast_P_pos.ne']; exact_mod_cast this

theorem sumG_le : 512 * (P * cavg (Gst (P := P))) ≤ (P + 512) * SG := by
  have := sum_step_le (P := P) 512 (by norm_num) Gv Gv_nonneg
  rw [SG_real]; unfold cavg Gst
  rw [mul_div_cancel₀ _ cast_P_pos.ne']; exact_mod_cast this

theorem conv_ge (x : ZMod P) :
    (P - 512) * (Sd (arc 512 x) : ℝ) ≤ 512 * ∑ w, Fst (x + w) * Gst w := by
  set j := arc 512 x
  set V : ℕ → ℝ := fun b => Gv b * min (Fv ((j + b) % 512)) (Fv ((j + b + 1) % 512)) with hV
  have hV0 : ∀ b, 0 ≤ V b := fun b => mul_nonneg (Gv_nonneg b) (le_min (Fv_nonneg _) (Fv_nonneg _))
  have hS : (Sd j : ℝ) = ∑ b ∈ range 512, V b := by
    rw [Sd_eq]; push_cast; refine sum_congr rfl fun b _ => ?_
    rfl
  have h1 := le_sum_step (P := P) 512 (by norm_num) V hV0
  have h2 := conv_lower (P := P) 512 (by norm_num) Fv Gv Gv_nonneg x
  rw [← sum_step (P := P) 512 (by norm_num) V] at h2
  rw [hS]
  have : (∑ w : ZMod P, V (arc 512 w)) ≤ ∑ w, Fst (x + w) * Gst w := h2
  push_cast at h1 ⊢
  nlinarith

theorem Q_eq (F G : ZMod P → ℝ) (x : ZMod P) :
    Q F G x = (∑ w, F (x + w) * G w) / (P * cavg F * cavg G) := by
  have e : (fun w => dens F (x + w) * dens G w) = fun w => F (x + w) * G w / (cavg F * cavg G) := by
    funext w; unfold dens; rw [div_mul_div_comm]
  unfold Q; rw [e, cavg_div_right]
  show (∑ w, F (x + w) * G w) / P / (cavg F * cavg G) = _
  rw [div_div, mul_assoc]

/-- The coordinate factor `M(x)^2 = |1 + e^{2πi x/P}|^2 = 4 cos^2(π x / P)`. -/
noncomputable def Mx (x : ZMod P) : ℝ := (2 * cos (π * x.val / P)) ^ 2

theorem point_bound (hP : 512 < P) (x : ZMod P) :
    Mx x * (Q Fst Gst x)⁻¹ ^ 10 ≤
      (Nd.getD (arc 512 x) 0 : ℝ) * 512 / 2 ^ 40 * ((P + 512) ^ 2 / (P * (P - 512))) ^ 10 := by
  have hj := arc_lt (P := P) 512 (by norm_num) x
  rw [Q_eq]
  have hPr : (512 : ℝ) < P := by exact_mod_cast hP
  apply point_alg (Mx x) (CU (yL 512 (arc 512 x)) : ℝ) SF SG (Sd (arc 512 x)) _ _ _ P _
    (by unfold Mx; positivity) (cos_sq_arc (P := P) 512 (by norm_num) x)
    (by rw [SF_real]; exact sum_pos (fun b hb => Fv_pos b (mem_range.mp hb)) (by simp))
    (by rw [SG_real]; exact sum_pos (fun b hb => Gv_pos b (mem_range.mp hb)) (by simp))
    (by exact_mod_cast Sd_pos _ hj)
    (sum_pos (fun w _ => mul_pos (Fst_pos _) (Gst_pos _)) univ_nonempty)
    (cavg_pos _ Fst_pos) (cavg_pos _ Gst_pos) hPr (cert_real _ hj) (conv_ge x) sumF_le sumG_le

theorem moment_bound (hP : 512 < P) :
    cavg (fun x : ZMod P => Mx x * (Q Fst Gst x)⁻¹ ^ 10) ≤
      131 / 100 * ((P + 512) / P) * ((P + 512) ^ 2 / (P * (P - 512))) ^ 10 := by
  have hPr : (512 : ℝ) < P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  set W : ℝ := ((P + 512) ^ 2 / (P * (P - 512))) ^ 10 with hW
  have hW0 : 0 ≤ W := by rw [hW]; have : (0:ℝ) < P - 512 := by linarith
                         positivity
  set B : ℕ → ℝ := fun b => (Nd.getD b 0 : ℝ) * 512 / 2 ^ 40 * W with hB
  have hB0 : ∀ b, 0 ≤ B b := fun b => by rw [hB]; positivity
  calc cavg (fun x : ZMod P => Mx x * (Q Fst Gst x)⁻¹ ^ 10)
      ≤ cavg (fun x : ZMod P => B (arc 512 x)) := cavg_le _ _ fun x => point_bound hP x
    _ = (∑ x : ZMod P, B (arc 512 x)) / P := rfl
    _ ≤ ((P + 512) * ∑ b ∈ range 512, B b) / 512 / P := by
        apply div_le_div_of_nonneg_right _ hP0.le
        rw [le_div_iff₀ (by norm_num)]
        have := sum_step_le (P := P) 512 (by norm_num) B hB0
        push_cast at this
        linarith
    _ = (P + 512) / P * W * ((∑ b ∈ range 512, (Nd.getD b 0 : ℝ)) / 2 ^ 40) := by
        rw [hB]; simp only; rw [← sum_mul, ← sum_div, ← sum_mul]; field_simp
    _ ≤ (P + 512) / P * W * (131 / 100) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := Nd_sum
        rw [Nd_sum_eq] at h
        have h' : (∑ b ∈ range 512, (Nd.getD b 0 : ℝ)) * 100 ≤ 131 * 2 ^ 40 := by exact_mod_cast h
        rw [div_le_iff₀ (by norm_num)]; linarith
    _ = 131 / 100 * ((P + 512) / P) * W := by ring

end SS.Fast.Filter
