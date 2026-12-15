import VerifiedTalmud.Catalog
/-! 173a:8–9. Rava reads the case as exceptional. Abaye extends the burden to other holders too. Abaye explains why brothers were mentioned despite a general rule, since one might expect special vigilance between brothers. -/
namespace Talmud.BrothersAndProofOfNoteOwnership
open Catalog

def paragraph8 : List String := ["איכא", "דאמרי", "אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "אחד", "מן", "האחין", "שהשטר", "חוב", "יוצא", "מתחת", "ידו", "עליו", "להביא", "ראיה", "אחין", "הוא", "דשמטו", "מהדדי", "אבל", "אחריני", "לא"]
def paragraph9 : List String := ["ואביי", "אחין", "איצטריכא", "ליה", "סלקא", "דעתך", "אמינא", "כיון", "דשמטו", "מהדדי", "אימא", "מיזדהר", "זהירי", "ולא", "צריכי", "להביא", "ראיה", "קמ\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev burden (abaye brothers : Bool) := abaye || brothers

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 26).take 1 = ["ואביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 11 = ["אחד", "מן", "האחין", "שהשטר", "חוב", "יוצא", "מתחת", "ידו", "עליו", "להביא", "ראיה"] ∧
     (words.drop 19).take 7 = ["אחין", "הוא", "דשמטו", "מהדדי", "אבל", "אחריני", "לא"]) ∧
    (burden a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 4 = ["ואביי", "אחין", "איצטריכא", "ליה"] ∧
     (words.drop 36).take 8 = ["אימא", "מיזדהר", "זהירי", "ולא", "צריכי", "להביא", "ראיה", "קמ\"ל"]) ∧
    (burden true b ≠ burden false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrothersAndProofOfNoteOwnership
