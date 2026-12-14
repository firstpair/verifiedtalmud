import VerifiedTalmud.Catalog
/-! 29b:12–13. The first flag marks the owner, the second the owner’s permission. A borrower or renter without permission may not pass the item on. The first flag marks use for a mitzva, the second that the rule against lending still applies. One might presume the owner is glad to have a mitzva done with his scroll; the baraita teaches that the rule prevails. -/
namespace Talmud.BorrowedTorahScrollNotLent
open Catalog

def paragraph12 : List String := ["אמר", "מר", "השואל", "ספר", "תורה", "מחבירו", "הרי", "זה", "לא", "ישאילנו", "לאחר", "מאי", "אריא", "ס\"ת", "אפי'", "כל", "מילי", "נמי", "דאמר", "ר\"ש", "בן", "לקיש", "כאן", "שנה", "רבי", "אין", "השואל", "רשאי", "להשאיל", "ואין", "השוכר", "רשאי", "להשכיר"]
def paragraph13 : List String := ["ס\"ת", "איצטריכא", "ליה", "מהו", "דתימא", "ניחא", "ליה", "לאיניש", "דתיעביד", "מצוה", "בממוניה", "קמ\"ל"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayPassOn (isOwner permission : Bool) : Bool := isOwner || permission
abbrev presumedConsent (mitzvaUse ruleOverrides : Bool) : Bool := mitzvaUse && !ruleOverrides

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 19).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  if p = «rabi» then decide ((words.drop 24).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 25).take 8 = ["אין", "השואל", "רשאי", "להשאיל", "ואין", "השוכר", "רשאי", "להשכיר"]) ∧
    (mayPassOn false false = false ∧ mayPassOn false true = true ∧ mayPassOn true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 36).take 5 = ["מהו", "דתימא", "ניחא", "ליה", "לאיניש"]) ∧
    (presumedConsent true true = false ∧ presumedConsent false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BorrowedTorahScrollNotLent
