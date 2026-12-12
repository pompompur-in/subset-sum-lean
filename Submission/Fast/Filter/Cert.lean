import Submission.Fast.Filter.Data
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.GetD

/-!
# Reading the kernel-checked certificate back as statements about finite sums
-/

open Finset

namespace SS.Fast.Filter

theorem list_sum_eq (l : List ℕ) : l.sum = ∑ b ∈ range l.length, l.getD b 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, sum_range_succ', ih]
    simp [add_comm]

theorem dotmin_eq : ∀ (n : ℕ) (gs fs fs' : List ℕ), gs.length = n → fs.length = n → fs'.length = n →
    dotmin gs fs fs' = ∑ b ∈ range n, gs.getD b 0 * min (fs.getD b 0) (fs'.getD b 0)
  | 0, gs, fs, fs', _, h2, _ => by
    obtain rfl : fs = [] := List.eq_nil_of_length_eq_zero h2
    cases gs <;> simp [dotmin]
  | n + 1, g :: gs, f :: fs, f' :: fs', h1, h2, h3 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    rw [dotmin, dotmin_eq n gs fs fs' h1 h2 h3, sum_range_succ']
    simp [add_comm]
  | n + 1, [], _, _, h, _, _ => by simp at h
  | n + 1, _ :: _, [], _, _, h, _ => by simp at h
  | n + 1, _ :: _, _ :: _, [], _, _, h => by simp at h

theorem rotate_getD (l : List ℕ) (j b : ℕ) (hb : b < l.length) :
    (l.rotate j).getD b 0 = l.getD ((b + j) % l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_rotate hb]

theorem checkAll_parts :
    (∀ j < 512, checkj j = true) ∧ Nd.sum * 100 ≤ 131 * 2 ^ 40 ∧ Fl.length = 512 ∧ Gl.length = 512 ∧
      Nd.length = 512 ∧ (∀ j < 512, 0 < Sd j) ∧ (∀ a ∈ Fl, 0 < a) ∧ (∀ a ∈ Gl, 0 < a) := by
  have h := checkAll_true
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem Fl_len : Fl.length = 512 := checkAll_parts.2.2.1
theorem Gl_len : Gl.length = 512 := checkAll_parts.2.2.2.1

theorem Fl_pos (b : ℕ) (hb : b < 512) : 0 < Fl.getD b 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [Fl_len]; exact hb)]
  exact checkAll_parts.2.2.2.2.2.2.1 _ (List.getElem_mem _)

theorem Gl_pos (b : ℕ) (hb : b < 512) : 0 < Gl.getD b 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [Gl_len]; exact hb)]
  exact checkAll_parts.2.2.2.2.2.2.2 _ (List.getElem_mem _)

theorem Sd_pos (j : ℕ) (hj : j < 512) : 0 < Sd j := checkAll_parts.2.2.2.2.2.1 j hj

theorem Nd_sum : Nd.sum * 100 ≤ 131 * 2 ^ 40 := checkAll_parts.2.1

theorem SF_eq : SF = ∑ b ∈ range 512, Fl.getD b 0 := by rw [SF, list_sum_eq, Fl_len]
theorem SG_eq : SG = ∑ b ∈ range 512, Gl.getD b 0 := by rw [SG, list_sum_eq, Gl_len]
theorem Nd_sum_eq : Nd.sum = ∑ b ∈ range 512, Nd.getD b 0 := by
  rw [list_sum_eq, checkAll_parts.2.2.2.2.1]

theorem Sd_eq (j : ℕ) : Sd j = ∑ b ∈ range 512,
    Gl.getD b 0 * min (Fl.getD ((j + b) % 512) 0) (Fl.getD ((j + b + 1) % 512) 0) := by
  rw [Sd, dotmin_eq 512 _ _ _ Gl_len (by rw [List.length_rotate, Fl_len])
    (by rw [List.length_rotate, Fl_len])]
  refine sum_congr rfl fun b hb => ?_
  have hb' : b < Fl.length := by rw [Fl_len]; exact mem_range.mp hb
  rw [rotate_getD _ _ _ hb', rotate_getD _ _ _ hb', Fl_len]
  congr 3 <;> ring_nf

/-- The per-arc certificate, over the reals. -/
theorem cert_real (j : ℕ) (hj : j < 512) :
    4 * ((CU (yL 512 j) : ℚ) : ℝ) ^ 2 * ((SF : ℝ) * SG) ^ 10 * 2 ^ 40 ≤
      (Nd.getD j 0 : ℝ) * 512 ^ 11 * (Sd j : ℝ) ^ 10 := by
  have h := checkAll_parts.1 j hj
  simp only [checkj, decide_eq_true_eq] at h
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  rw [show Mm = 512 from rfl] at h'
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat] at h'
  exact h'

end SS.Fast.Filter
