import VerifiedTalmud.Catalog
/-! 21a:12. Hold fixed that the animal eats food at the side. Compare turning from the square and moving to the side. -/
namespace Talmud.EatingAtSquareEdge
open Catalog

def damage (p : Person) (moved : Bool) := p = «rav» ∨ moved = true
theorem conflict (m : Bool) : (damage «rav» m ∧ ¬ damage «shmuel-(amora)» m) ↔ m = false := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  cases m <;> simp [damage,h]
theorem shared (m : Bool) : (damage «rav» m ∧ damage «shmuel-(amora)» m) ↔ m = true := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [damage,h]

end Talmud.EatingAtSquareEdge
