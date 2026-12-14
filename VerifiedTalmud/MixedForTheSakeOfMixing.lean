import VerifiedTalmud.Catalog
/-! 3b:14–16. The intent is merely for “mixing”, which is not a name of the offering, so it does not disqualify; the second flag marks a term that names the offering. The offering itself is called shelamim, so intent for it is intent for another offering and counts. -/
namespace Talmud.MixedForTheSakeOfMixing
open Catalog

def paragraph14 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "חרבה", "משום", "בלולה", "אמאי", "אמר", "ר\"ש", "א\"ל", "לשום", "בילה", "בעלמא"]
def paragraph15 : List String := ["אי", "הכי", "לשום", "שלמים", "נמי", "לשום", "שלמים", "בעלמא"]
def paragraph16 : List String := ["הכי", "השתא", "התם", "זבח", "גופה", "איקרי", "שלמים", "דכתיב", "(ויקרא", "ז,", "לג)", "המקריב", "את", "דם", "השלמים", "הזורק", "את", "דם", "השלמים", "הכא", "מנחה", "גופה", "מי", "איקרי", "בלולה", "(ויקרא", "ז,", "י)", "וכל", "מנחה", "בלולה", "בשמן", "כתיב", "בלולה", "בשמן", "איקרי", "בלולה", "סתמא", "לא", "איקרי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev intentCounts (forOther termNamesOffering : Bool) := forOther && termNamesOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 3 = ["לרב", "אשי", "חרבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 3 = ["לשום", "בילה", "בעלמא"]) ∧
    (intentCounts f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 4 = ["זבח", "גופה", "איקרי", "שלמים"]) ∧
    (intentCounts true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MixedForTheSakeOfMixing
