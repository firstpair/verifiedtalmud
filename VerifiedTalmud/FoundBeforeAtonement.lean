import VerifiedTalmud.Catalog
/-! 80a:7. DISPUTE Compare the timing of recovery of the original animal, assuming atonement will have been made with one of the two. -/
namespace Talmud.FoundBeforeAtonement
open Catalog

def death (p : Option Person) (before : Bool) := before = false ∨ p = some «rabi»

theorem earlier (b : Bool) : (death (some «rabi») b ∧ ¬death none b) ↔ b = true := by
  simp [death]

theorem later (b : Bool) : (death (some «rabi») b ∧ death none b) ↔ b = false := by
  simp [death]

end Talmud.FoundBeforeAtonement
