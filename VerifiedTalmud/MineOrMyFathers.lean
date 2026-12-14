import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 76a:2–4. Record the direction of the objection as the paragraph states it. The proof is that the husband saw the blemish and accepted it; both are needed. -/
namespace Talmud.MineOrMyFathers
open Catalog

def paragraph2 : List String := ["רב", "אשי", "אמר", "רישא", "מנה", "לאבא", "בידך", "וסיפא", "מנה", "לי", "בידך"]
def paragraph3 : List String := ["איתיביה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "מודה", "ר\"מ", "במומין", "הראויין", "לבא", "עמה", "מבית", "אביה", "שעל", "האב", "להביא", "ראיה", "ואמאי", "מנה", "לי", "בידך", "הוא"]
def paragraph4 : List String := ["הכא", "במאי", "עסקינן", "ביתירת", "יתירת", "מאי", "ראיה", "מייתי", "ראיה", "דראה", "וניפייס", "הוא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev objectionTo (p : Person) : Option Person := if p = «rav-aha-b-rav-avya» then some «rav-ashi» else none
abbrev reconciled (saw accepted : Bool) := saw && accepted

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 13).take 4 = ["אחא", "בריה", "דרב", "אויא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     (words.drop 11).take 8 = ["איתיביה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי"]) ∧
    (objectionTo «rav-aha-b-rav-avya» = some «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     (words.drop 43).take 5 = ["מייתי", "ראיה", "דראה", "וניפייס", "הוא:"]) ∧
    (reconciled s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.MineOrMyFathers
