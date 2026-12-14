import VerifiedTalmud.Catalog
/-! 62a:12. The first flag marks a Torah scholar, the second a priest. Rava allows a scholar to ask that his case be heard first. The sons of David are called priests: as a priest takes first, so does a Torah scholar. -/
namespace Talmud.ScholarTakesFirst
open Catalog

def words : List String := ["אמר", "רבא", "שרי", "ליה", "לצורבא", "מרבנן", "למימר", "צורבא", "מרבנן", "אנא", "שרו", "לי", "תיגראי", "ברישא", "דכתיב", "(שמואל", "ב", "ח,", "יח)", "ובני", "דוד", "כהנים", "היו", "מה", "כהן", "נוטל", "בראש", "אף", "תלמיד", "חכם", "נוטל", "בראש", "וכהן", "מנא", "לן", "דכתיב", "(ויקרא", "כא,", "ח)", "וקדשתו", "כי", "את", "לחם", "(ה')", "אלהיך", "הוא", "מקריב", "ותנא", "דבי", "רבי", "ישמעאל", "וקדשתו", "לכל", "דבר", "שבקדושה"]

abbrev goesFirst (scholar priest : Bool) : Bool := scholar || priest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "שרי"]) else
  if p = «king-david» then decide ((words.drop 19).take 3 = ["ובני", "דוד", "כהנים"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 10).take 4 = ["שרו", "לי", "תיגראי", "ברישא"]) ∧
    (goesFirst true p = true ∧ (goesFirst s p = false ↔ s = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 23).take 4 = ["מה", "כהן", "נוטל", "בראש"]) ∧
    (goesFirst false true = true ∧ goesFirst s true = goesFirst true p) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.ScholarTakesFirst
