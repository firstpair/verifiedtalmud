import VerifiedTalmud.Catalog
/-! 59b:19. Contrast ring body with seal. True stands for metal and false for coral. -/
namespace Talmud.RingMaterial
open Catalog

def liable (p : Person) (body signet : Bool) := if p = «rabbi-nehemiyah» then signet else body
theorem split (b s : Bool) : (liable «rabbi-nehemiyah» b s ≠ b) ↔ b ≠ s := by cases b <;> cases s <;> decide
theorem stable (a b s t : Bool) : liable «rabbi-nehemiyah» a s = liable «rabbi-nehemiyah» b t ↔ s = t := by simp [liable]

end Talmud.RingMaterial
