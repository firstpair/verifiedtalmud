import VerifiedTalmud.Catalog
/-! 10a:12–13. The flags mark a capital case and a case of lashes; any other case is assumed to need three judges. The lashes are given in multiples of three, so the count is rounded down to a multiple of three. -/
namespace Talmud.LashesInPlaceOfDeath
open Catalog

def paragraph12 : List String := ["רבא", "אמר", "מלקות", "במקום", "מיתה", "עומדת", "אמר", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "אי", "הכי", "אומדנא", "למה", "לי", "למחייה", "ואי", "מאית", "לימות"]
def paragraph13 : List String := ["א\"ל", "אמר", "קרא", "(דברים", "כה,", "ג)", "ונקלה", "אחיך", "לעיניך", "כי", "מחית", "אגבא", "דחיי", "מחית", "אלא", "הא", "דתניא", "אמדוהו", "לקבל", "עשרים", "אין", "מכין", "אותו", "אלא", "מכות", "הראויות", "להשתלש", "וכמה", "הן", "תמני", "סרי"]

def words : List String := paragraph12 ++ paragraph13
abbrev courtSize (capital lashes : Bool) : Nat := if capital || lashes then 23 else 3
def lashesGiven (estimate : Nat) : Nat := estimate / 3 * 3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 7).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 4 = ["מלקות", "במקום", "מיתה", "עומדת"]) ∧
    (courtSize false true = 23 ∧ courtSize true false = 23 ∧ courtSize false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 14 = ["אמדוהו", "לקבל", "עשרים", "אין", "מכין", "אותו", "אלא", "מכות", "הראויות", "להשתלש", "וכמה", "הן", "תמני", "סרי"]) ∧
    (e = 20 → lashesGiven e = 18) := by
  refine ⟨by decide, ?_⟩
  unfold lashesGiven
  omega

end Talmud.LashesInPlaceOfDeath
