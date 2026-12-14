import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 70a:8-9. Rav Ashi supplies a court-supervised route when scrap gold is unavailable.
MODEL: Aggregate trustworthiness and compliance as one test. Require undisputed assets, trustworthiness and court involvement for the alternative to scrap gold.
-/
namespace Talmud.OrphanFundAlternative
open Catalog

def test (v : Person) (g u t c : Prop) := v=«rav-ashi» ∧ (g ∨ (u ∧ t ∧ c))

theorem criterion (g u t c : Prop) :
    test «rav-ashi» g u t c ∧ ¬test «rav-ashi» g u t False ↔ ¬g ∧ u ∧ t ∧ c := by
  simp [test] at * <;> grind

theorem boundary (g u t : Prop) :
    (test «rav-ashi» g u t True ↔ g) ↔ g ∨ ¬u ∨ ¬t := by
  simp [test] at * <;> grind

end Talmud.OrphanFundAlternative
