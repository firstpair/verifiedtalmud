import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 79a:2-3. Pappa treats glassware like riding for replacement of a sick rented donkey.
MODEL: Contrast Pappa’s extension with a hypothetical riding-only rule. Exclude the separate case of death on the journey.
-/
namespace Talmud.FragileCargo
open Catalog

def replaceDue (v : Option Person) (ride glass : Prop) :=
  ride ∨ (v=some «rav-pappa» ∧ glass)

theorem difference (r g : Prop) :
    replaceDue (some «rav-pappa») r g ∧ ¬replaceDue none r g ↔ ¬r ∧ g := by
  simp [replaceDue] <;> grind

theorem sufficiency (g : Prop) :
    (∀ r, replaceDue (some «rav-pappa») r g) ↔ g := by
  constructor
  · intro h; simpa [replaceDue] using h False
  · intro h r; simp [replaceDue,h]

end Talmud.FragileCargo
