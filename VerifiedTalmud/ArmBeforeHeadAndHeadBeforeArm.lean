import VerifiedTalmud.Catalog
/-! 36a:5–6. The first flag marks the head phylactery being on, the second the arm phylactery. One puts on the arm first, then the head, so the head is never on without the arm. The flags are as before. “Between your eyes” teaches that while the head phylactery is on, both must be on; so with the head on, the state is valid exactly when the arm is on. Plain Rabba is taken to be Rabba bar Naḥmani. -/
namespace Talmud.ArmBeforeHeadAndHeadBeforeArm
open Catalog

def paragraph5 : List String := ["תנא", "כשהוא", "מניח", "מניח", "של", "יד", "ואחר", "כך", "מניח", "של", "ראש", "וכשהוא", "חולץ", "חולץ", "של", "ראש", "ואחר", "כך", "חולץ", "של", "יד", "בשלמא", "כשהוא", "מניח", "מניח", "של", "יד", "ואח\"כ", "מניח", "של", "ראש", "דכתיב", "(דברים", "ו,", "ח)", "וקשרתם", "לאות", "על", "ידך", "והדר", "והיו", "לטוטפת", "בין", "עיניך"]
def paragraph6 : List String := ["אלא", "כשהוא", "חולץ", "חולץ", "של", "ראש", "ואח\"כ", "חולץ", "של", "יד", "מנלן", "אמר", "רבה", "רב", "הונא", "אסברא", "לי", "אמר", "קרא", "והיו", "לטוטפת", "בין", "עיניך", "כל", "זמן", "שבין", "עיניך", "יהו", "שתים"]

def words : List String := paragraph5 ++ paragraph6
abbrev validState (head arm : Bool) : Bool := !head || arm

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 55).take 2 = ["אמר", "רבה"]) else
  if p = «rav-huna» then decide ((words.drop 57).take 3 = ["רב", "הונא", "אסברא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 3).take 8 = ["מניח", "של", "יד", "ואחר", "כך", "מניח", "של", "ראש"]) ∧
    (validState false a = true ∧ validState true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 67).take 6 = ["כל", "זמן", "שבין", "עיניך", "יהו", "שתים"]) ∧
    (validState true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ArmBeforeHeadAndHeadBeforeArm
