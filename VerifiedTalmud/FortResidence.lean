import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 11a:4. Safra treats the structure as reinforcement, but Abaye finds an independent residential ground.
MODEL: Test the proposed grounds for obligation before the danger qualification in 11a:5.
-/
namespace Talmud.FortResidence
open Catalog

def ground (v : Person) (gate resident : Prop) :=
  gate ∨ (v=«abaye» ∧ resident)

theorem challenge (g r : Prop) :
    ground «abaye» g r ∧ ¬ground «rav-safra» g r ↔ ¬g ∧ r := by
  simp [ground,«abaye»,«rav-safra»]; grind

theorem inference (r : Prop) :
    (∀ g, ground «abaye» g r → g) ↔ ¬r := by
  constructor
  · intro h x; exact h False (Or.inr ⟨rfl,x⟩)
  · simp [ground]; grind

end Talmud.FortResidence
