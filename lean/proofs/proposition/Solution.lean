import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

private theorem gapProof.six {k : ℕ} (h : sixRoot k) : ¬ 3 ∣ k := by
  obtain ⟨p, hp, hq, hsq⟩ := h
  intro hdiv
  have hk : k % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hk₂ : k^2 % 3 = 0 := by rw [Nat.pow_mod, hk]
  have hp₀ : p % 3 = 0 := by omega
  have hp₃ : p = 3 := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hp₀)).resolve_left
    (by decide) |>.symm
  subst p
  exact (show ¬ Nat.Prime 9 by decide) hq

private theorem gapProof.twin {k : ℕ} (h : twinRoot k) : 3 ∣ k := by
  obtain ⟨p, hp, hq, hsq⟩ := h
  have hp2 := hp.two_le
  have hmod : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hp₂ : p % 3 = 2 := by
    interval_cases hpm : p % 3
    · have hp₃ : p = 3 := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hpm)).resolve_left
        (by decide) |>.symm
      have hk8 : k^2 = 8 := by omega
      by_cases hkl : k ≤ 2
      · have hle : k^2 ≤ 2^2 := Nat.pow_le_pow_left hkl 2
        omega
      · have hle : 3^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) 2
        omega
    · have hq₀ : (p+2) % 3 = 0 := by omega
      have he := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hq₀)).resolve_left
        (by decide)
      omega
    · rfl
  have hksq : k^2 % 3 = 0 := by omega
  rw [Nat.pow_mod] at hksq
  have hklt : k % 3 < 3 := Nat.mod_lt _ (by decide)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases hkm : k % 3 <;> norm_num at *

theorem wishpool_solution : wishpool_target_prop :=
  ⟨fun _ => gapProof.six, fun _ => gapProof.twin, fun _ hs ht => gapProof.six hs (gapProof.twin ht)⟩
