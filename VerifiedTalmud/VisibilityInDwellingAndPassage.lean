import VerifiedTalmud.Catalog
/-! 3a:10–11. True denotes the sukkah. Compare the proposed distinction with visibility in both settings above twenty cubits. Model the opposite inference from learning the alley dispute alone. -/
namespace Talmud.VisibilityInDwellingAndPassage
open Catalog

def paragraph10 : List String := ["אלמא", "גבי", "סוכה", "נמי", "בהיכרא", "פליגי", "איפלוגי", "בתרתי", "למה", "לי"]
def paragraph11 : List String := ["צריכא", "דאי", "אשמעינן", "גבי", "סוכה", "בהא", "קאמר", "ר'", "יהודה", "כיון", "דלישיבה", "עבידא", "שלטא", "ביה", "עינא", "אבל", "מבוי", "דלהילוך", "עביד", "אימא", "מודה", "להו", "לרבנן", "ואי", "אשמעינן", "בהא", "בהא", "קאמרי", "רבנן", "אבל", "בהך", "אימא", "מודו", "ליה", "לר'", "יהודה", "צריכא"]

def words : List String := paragraph10 ++ paragraph11
abbrev visibleAbove (dwelling allowBoth onlyDwelling : Bool) := allowBoth || (dwelling && onlyDwelling)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 6 = ["כיון", "דלישיבה", "עבידא", "שלטא", "ביה", "עינא"] ∧
     (words.drop 25).take 8 = ["אבל", "מבוי", "דלהילוך", "עביד", "אימא", "מודה", "להו", "לרבנן"]) ∧
    (visibleAbove d false true ≠ visibleAbove d true false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 14 = ["ואי", "אשמעינן", "בהא", "בהא", "קאמרי", "רבנן", "אבל", "בהך", "אימא", "מודו", "ליה", "לר'", "יהודה", "צריכא"]) ∧
    (visibleAbove d false false ≠ visibleAbove d false true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VisibilityInDwellingAndPassage
