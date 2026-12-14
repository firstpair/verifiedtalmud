import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 41a:12. Rav Yeimar challenges treating scholarly standing as authority to collect and proposes withholding adjudication.
MODEL: Compare two responses to a disputed claim. Flags denote an independent collection ground, collection and hearing the case. Require both a ground and a hearing for collection in the model.
-/
namespace Talmud.ScholarCollectionChallenge
open Catalog

def test (v : Person) (g c h : Prop) := v=«rav-yeimar» ∧ (((c → g ∧ h) ∧ ¬h))

theorem criterion (g c : Prop) :
    test «rav-yeimar» g c False ↔ ¬c := by
  simp [test] at * <;> grind

theorem boundary (g c h : Prop) (q : test «rav-yeimar» g c h) :
    test «rav-yeimar» (¬g) c h ∧ ¬test «rav-yeimar» g (¬c) h := by
  simp [test] at * <;> grind

end Talmud.ScholarCollectionChallenge
