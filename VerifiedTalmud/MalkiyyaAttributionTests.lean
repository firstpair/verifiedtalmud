import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 21a:12-13. Pappa distinguishes independent statements from explanations of earlier texts. The other list assigns the maidservants case to Malkiyyu.
MODEL: Compare assignment to Malkiyyu under the two systems. Leave the distinct similarly named Malkiyya outside the catalog relation.
-/
namespace Talmud.MalkiyyaAttributionTests
open Catalog

def test (v : Person) (target : Person) (byGenre listedAsHis gloss : Prop) := v=«rav-pappa» ∧ target=«rav-malkiyu» ∧ (byGenre ∧ ¬gloss ∨ ¬byGenre ∧ listedAsHis)

theorem criterion (l g : Prop) :
    test «rav-pappa» «rav-malkiyu» False l g ∧ ¬test «rav-pappa» «rav-malkiyu» True l g ↔ l ∧ g := by
  simp [test,«rav-pappa»,«rav-malkiyu»] at * <;> grind

theorem boundary (l g : Prop) :
    (test «rav-pappa» «rav-malkiyu» True l g ↔ test «rav-pappa» «rav-malkiyu» False l g) ↔ (l ↔ ¬g) := by
  simp [test,«rav-pappa»,«rav-malkiyu»] at * <;> grind

end Talmud.MalkiyyaAttributionTests
