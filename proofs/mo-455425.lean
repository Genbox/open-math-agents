import OMAStatements.S_mo_455425
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  refine ⟨?_, ?_⟩
  · exact ⟨fun a b h => by simpa using h, fun y => ⟨y - 1, by simp⟩⟩
  · have hm : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
      intro a b hab
      have h1 : a ^ 101 < b ^ 101 := Odd.strictMono_pow (by decide) hab
      have h2 : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide) hab
      show a ^ 101 + a ^ 3 + 17 < b ^ 101 + b ^ 3 + 17
      linarith
    refine ⟨hm.injective, ?_⟩
    have hc : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
    apply hc.surjective
    · have key : ∀ x : ℝ, 1 ≤ x → x + 17 ≤ x ^ 101 + x ^ 3 + 17 := by
        intro x hx
        have h1 : x ≤ x ^ 101 := le_self_pow₀ hx (by norm_num)
        have h2 : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
        linarith
      have hl : Tendsto (fun x : ℝ => x + 17) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      refine tendsto_atTop_mono' _ ?_ hl
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx using key x hx
    · have key : ∀ x : ℝ, x ≤ -1 → x ^ 101 + x ^ 3 + 17 ≤ x + 17 := by
        intro x hx
        have h1 : -x ≤ (-x) ^ 101 := le_self_pow₀ (by linarith) (by norm_num)
        have h2 : -x ≤ (-x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        have e1 : (-x) ^ 101 = -x ^ 101 := Odd.neg_pow (by decide) x
        have e2 : (-x) ^ 3 = -x ^ 3 := Odd.neg_pow (by decide) x
        linarith
      have hl : Tendsto (fun x : ℝ => x + 17) atBot atBot :=
        tendsto_atBot_add_const_right _ _ tendsto_id
      refine tendsto_atBot_mono' _ ?_ hl
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx using key x hx
