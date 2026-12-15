import VerifiedTalmud.Catalog
/-! 9b:14–15. The first flag says he declared “I acquired it” on lifting it, the second that he first handed it to the rider. Rav Naḥman cites the mishna: declaring on lifting acquires; declaring after giving says nothing. The first flag says the gleaner is himself poor, the second that one follows Rav Naḥman’s reading against Ulla, that the dispute is even from a poor man to a poor man. Only a poor gleaner under Ulla’s reading is outside the dispute. -/
namespace Talmud.PoorToPoorAndTheRidersFind
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "רב", "נחמן", "לעולא", "ולימא", "מר", "מעני", "לעני", "מחלוקת", "דהא", "מציאה", "הכל", "עניים", "אצלה", "ותנן", "היה", "רוכב", "על", "גבי", "בהמה", "וראה", "את", "המציאה", "ואמר", "לחבירו", "תנה", "לי", "נטלה", "ואמר", "אני", "זכיתי", "בה", "זכה", "בה"]
def paragraph15 : List String := ["אי", "אמרת", "בשלמא", "מעני", "לעני", "מחלוקת"]

def words : List String := paragraph14 ++ paragraph15
abbrev pedestrianKeeps (claimedOnLifting gaveFirst : Bool) : Bool := claimedOnLifting && !gaveFirst
abbrev disputeCovers (gleanerPoor nachmanReading : Bool) : Bool := !gleanerPoor || nachmanReading

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «ulla» then decide ((words.drop 4).take 1 = ["לעולא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 28).take 7 = ["נטלה", "ואמר", "אני", "זכיתי", "בה", "זכה", "בה"]) ∧
    (pedestrianKeeps true false = true ∧ pedestrianKeeps true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 35).take 6 = ["אי", "אמרת", "בשלמא", "מעני", "לעני", "מחלוקת"]) ∧
    (disputeCovers a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PoorToPoorAndTheRidersFind
