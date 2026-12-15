import VerifiedTalmud.Catalog
/-! 43a:1–2. Fix a direct ban on lending and track the additional borrowing ban. Compare Yose bar Hanina’s explanation and Abaye’s safeguard. Hold the original vow fixed and vary whether there is a reciprocal vow. -/
namespace Talmud.ReciprocalVowsAndTheBorrowingDecree
open Catalog

def paragraph1 : List String := ["גמ׳", "בשלמא", "לא", "ילונו", "דקא", "מהני", "ליה", "אלא", "לא", "ילוה", "הימנו", "מאי", "קא", "מהני", "ליה", "ובשלמא", "לא", "ילוה", "הימנו", "ולא", "יקח", "הימנו", "דקמיתהני", "מיניה", "אלא", "לא", "ישאל", "הימנו", "מאי", "קא", "מיתהני", "מיניה"]
def paragraph2 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "כגון", "שנדרו", "הנאה", "זה", "מזה", "אביי", "אמר", "גזירה", "לשאול", "משום", "להשאיל", "וכן", "בכולהו", "גזירה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev barred (reciprocal decree : Bool) := (true,reciprocal || decree)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 33).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «abaye» then decide ((words.drop 41).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 5 = ["כגון", "שנדרו", "הנאה", "זה", "מזה"] ∧
     (words.drop 41).take 6 = ["אביי", "אמר", "גזירה", "לשאול", "משום", "להשאיל"]) ∧
    (barred true false = barred false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 9 = ["אביי", "אמר", "גזירה", "לשאול", "משום", "להשאיל", "וכן", "בכולהו", "גזירה:"]) ∧
    (barred m true ≠ barred m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ReciprocalVowsAndTheBorrowingDecree
