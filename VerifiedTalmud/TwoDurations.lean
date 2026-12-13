import VerifiedTalmud.Catalog
/-! 85a:3. Represent the two variants in the order of ailments stated, without attempting diagnoses. Study the information retained by their common total. -/
namespace Talmud.TwoDurations
open Catalog

def version (p : Person) (a b : Nat) := p = «rabi» ∧ (a = 6 ∧ b = 7 ∨ a = 7 ∧ b = 6)
theorem characterize (a b : Nat) : version «rabi» a b ↔ a+b = 13 ∧ a ≤ 7 ∧ b ≤ 7 := by
  simp [version]; omega
theorem order (a b : Nat) (h : version «rabi» a b) :
    (version «rabi» b a ∧ a ≠ b) ∧ (a < b ↔ a = 6) := by
  rw [characterize] at h ⊢; omega
theorem alternative (a b c d : Nat) (u : version «rabi» a b) (v : version «rabi» c d) (ne : a ≠ c) :
    (a,b) = (d,c) := by
  rw [characterize] at u v; simp; omega

end Talmud.TwoDurations
