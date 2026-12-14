import VerifiedTalmud.Catalog
/-! 60a:11–12. A projection into the public domain cannot be kept (first flag false), whatever is waived. His protrudes into an alley, whose residents waive their right; it stands only with that waiver (second flag). -/
namespace Talmud.AmisProjectionIntoTheAlley
open Catalog

def paragraph11 : List String := ["אין", "מוציאין", "זיזין", "וגזוזטראות", "וכו':", "ר'", "אמי", "הוה", "ליה", "זיזא", "דהוה", "נפיק", "למבואה", "וההוא", "גברא", "נמי", "הוה", "ליה", "זיזא", "דהוה", "מפיק", "לרה\"ר", "(הוו", "קא", "מעכבי", "עליה", "בני", "רה\"ר)", "אתא", "לקמיה", "דר'", "אמי", "א\"ל", "זיל", "קוץ"]
def paragraph12 : List String := ["אמר", "ליה", "והא", "מר", "נמי", "אית", "ליה", "דידי", "למבואה", "מפיק", "בני", "מבואה", "מחלין", "גבאי", "דידך", "לרשות", "הרבים", "מפיק", "מאן", "מחיל", "גבך:"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayKeep (intoAlley residentsWaived : Bool) := intoAlley && residentsWaived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 6).take 4 = ["אמי", "הוה", "ליה", "זיזא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 6 = ["וההוא", "גברא", "נמי", "הוה", "ליה", "זיזא"]) ∧
    (mayKeep false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 45).take 4 = ["בני", "מבואה", "מחלין", "גבאי"]) ∧
    (mayKeep true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AmisProjectionIntoTheAlley
