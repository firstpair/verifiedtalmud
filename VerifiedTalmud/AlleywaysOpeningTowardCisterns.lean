import VerifiedTalmud.Catalog
/-! 22b:12–14. Compare the final six words before and after the correction from in to toward. True selects impurity and false selects Shabbat. Yehuda is proposed in a question, without settling authorship. -/
namespace Talmud.AlleywaysOpeningTowardCisterns
open Catalog

def paragraph12 : List String := ["ת\"ש", "מבואות", "המפולשות", "בבורות", "בשיחין", "ובמערות", "רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"]
def paragraph13 : List String := ["בבורות", "סלקא", "דעתך", "אלא", "לבורות", "רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"]
def paragraph14 : List String := ["מני", "אילימא", "רבנן", "השתא", "ומה", "התם", "דניחא", "תשמישתיה", "אמרי", "לא", "אתו", "רבים", "ומבטלי", "לה", "הכא", "דלא", "ניחא", "תשמישתיה", "לא", "כ\"ש", "אלא", "לאו", "ר'", "יהודה", "היא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev publicDomain (purity : Bool) := purity
abbrev classification := paragraph12.reverse.take 6
abbrev candidate := «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 45).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["בבורות", "בשיחין", "ובמערות"] ∧
     (words.drop 15).take 8 = ["אלא", "לבורות", "רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"]) ∧
    (classification = paragraph13.reverse.take 6 ∧ classification.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"] ∧
     (words.drop 43).take 5 = ["אלא", "לאו", "ר'", "יהודה", "היא"]) ∧
    (candidate = «rabbi-yehudah-b-ilai» ∧ (publicDomain p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AlleywaysOpeningTowardCisterns
