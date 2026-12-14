import VerifiedTalmud.Catalog
/-! 54a:11–12. When it is both in your mouth and in your heart to do it; the flags mark speech and intent. When the speech of his lips is not withheld, that is, when he studies aloud; the first flag marks speech. -/
namespace Talmud.NearInMouthAndHeart
open Catalog

def paragraph11 : List String := ["ר'", "יצחק", "אמר", "מהכא", "(דברים", "ל,", "יד)", "כי", "קרוב", "אליך", "הדבר", "מאד", "בפיך", "ובלבבך", "לעשותו", "אימתי", "קרוב", "אליך", "בזמן", "שבפיך", "ובלבבך", "לעשותו"]
def paragraph12 : List String := ["רבא", "אמר", "מהכא", "(תהלים", "כא,", "ג)", "תאות", "לבו", "נתתה", "לו", "וארשת", "שפתיו", "בל", "מנעת", "סלה", "אימתי", "תאות", "לבו", "נתתה", "לו", "בזמן", "שארשת", "שפתיו", "בל", "מנעת", "סלה"]

def words : List String := paragraph11 ++ paragraph12
abbrev near (inMouth inHeart : Bool) : Bool := inMouth && inHeart
abbrev granted (lipsSpoke desire : Bool) : Bool := lipsSpoke && desire

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["ר'", "יצחק", "אמר"]) else
  if p = «rava» then decide ((words.drop 22).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["אימתי", "קרוב", "אליך", "בזמן", "שבפיך", "ובלבבך", "לעשותו"]) ∧
    (near true h = h ∧ near false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 6 = ["בזמן", "שארשת", "שפתיו", "בל", "מנעת", "סלה"]) ∧
    (granted false d = false ∧ granted true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NearInMouthAndHeart
