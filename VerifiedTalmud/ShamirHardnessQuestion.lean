import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48b:14. The baraita asks how the shamir could be kept if no hard thing withstands it.
MODEL: Treat the text as a narrative puzzle. Suppose exposure of an unprotected hard container would preclude successful keeping and an intervening layer could prevent direct contact. Make no physical claim.
-/
namespace Talmud.ShamirHardnessQuestion
open Catalog

def test (h e k : Prop) := h → e → ¬k

theorem criterion (h e : Prop) :
    (test h e True ∧ h) ↔ h ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (h e k : Prop) (q : test h e k) :
    (¬test h True k ↔ h ∧ k ∧ ¬e) ∧ (e ∧ k → ¬h) := by
  simp [test] at * <;> grind

end Talmud.ShamirHardnessQuestion
