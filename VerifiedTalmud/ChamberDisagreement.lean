import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 10b:2-6. Abaye places the chamber dispute outside the seven days. Rava places it within them, distinguishing Rabbi Yehuda’s rabbinic requirement.
MODEL: Track disagreement at the level discussed by each reconstruction. For Rava exclude the supplemental enactment when identifying the disagreement.
-/
namespace Talmud.ChamberDisagreement
open Catalog

def divided (v : Person) (during : Prop) :=
  if v=«abaye» then ¬during else during

theorem separation (p : Prop) :
    ¬(divided «abaye» p ↔ divided «rava» p) := by
  simp [divided,«abaye»,«rava»]

theorem coverage (p q : Prop) :
    ((divided «abaye» p ∨ divided «abaye» q) ∧ (divided «rava» p ∨ divided «rava» q)) ↔ ¬(p ↔ q) := by
  simp [divided,«abaye»,«rava»]; grind

end Talmud.ChamberDisagreement
