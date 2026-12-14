import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 17a:2-5. Rava’s reading of Rabbi Akiva treats Sabbaths as one entity, raising a problem in explaining both reports about Rabban Gamliel.
MODEL: For a pair of half measures model aggregation by route. In labor error use unity of Sabbaths, in Sabbath error use lack of awareness for a half measure. The separate-entity alternative is the reply about Rabban Gamliel.
-/
namespace Talmud.SabbathEntityReports
open Catalog

def test (v w : Person) (u l s : Prop) := v=«rava» ∧ w=«rabbi-akiva» ∧ ((l ∧ u ∨ ¬l ∧ s))

theorem criterion (u s : Prop) :
    test «rava» «rabbi-akiva» u True s ∧ test «rava» «rabbi-akiva» u False s ↔ u ∧ s := by
  simp [test,«rava»,«rabbi-akiva»] at * <;> grind

theorem boundary (u : Prop) :
    test «rava» «rabbi-akiva» u False True ∧ ¬test «rava» «rabbi-akiva» u True True ↔ ¬u := by
  simp [test,«rava»,«rabbi-akiva»] at * <;> grind

end Talmud.SabbathEntityReports
