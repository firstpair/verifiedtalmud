import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 72a:3. Rami bar Abba singles out Shunya and Guvya. The subsequent report includes Tzitzora.
MODEL: Compare towns mentioned, without treating omission as a rejection or asserting genealogical facts.
-/
namespace Talmud.ThirdTownExtension
open Catalog

def test (v : Person) (shunya guvya tzitzora extended : Prop) := v=«rami-b-abba» ∧ (shunya ∨ guvya ∨ extended ∧ tzitzora)

theorem criterion (s g t : Prop) :
    test «rami-b-abba» s g t True ∧ ¬test «rami-b-abba» s g t False ↔ t ∧ ¬s ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (s g t : Prop) :
    (test «rami-b-abba» s g t False ↔ test «rami-b-abba» s g t True) ↔ (t → s ∨ g) := by
  simp [test] at * <;> grind

end Talmud.ThirdTownExtension
