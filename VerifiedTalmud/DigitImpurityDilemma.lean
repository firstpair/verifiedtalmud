import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 45a:11-14. Yoḥanan questions a single limb criterion for contact and tent impurity. Pappa supplies an extra decree for contact while retaining a distinction.
MODEL: Model an uncounted digit and the contrast between uniform treatment and an additional contact ground.
-/
namespace Talmud.DigitImpurityDilemma
open Catalog

def test (v : Person) (limb decree contact tent : Prop) := (contact ↔ (limb ∨ v=«rav-pappa» ∧ decree)) ∧ (tent ↔ limb) ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rav-pappa»)

theorem criterion (l d : Prop) :
    ¬test «rabbi-yochanan-b-napacha» l d True False := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-pappa»] at * <;> grind

theorem boundary (l d : Prop) :
    test «rav-pappa» l d True False ↔ ¬l ∧ d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-pappa»] at * <;> grind

end Talmud.DigitImpurityDilemma
