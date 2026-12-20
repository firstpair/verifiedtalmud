import VerifiedTalmud.Catalog
/-! 5b:12. The short reply introduces Rav Yosef’s answer. First ignore the difference in obligation. With the same perceived risk the test gives the same result for either marriage on that assumption. Ordinary remarriage to another is voluntary for him. Compare that case with an imposed duty under the proposed levirate reading. The reply turns on compulsion given the shared concern. -/
namespace Talmud.AnImposedOrChosenMarriage
open Catalog

def words : List String := ["אמר", "ליה"]
def context5bp10 : List String := ["ואית", "דאמרי", "אמר", "רב", "יוסף", "רחמנא", "אמר", "ויצאה", "מביתו", "והלכה", "והיתה", "לאיש", "אחר", "דלא", "ליסתריה", "לביתיה", "ואת", "אמרת", "תתייבם", "נמי", "יבומי"]
def context5bp11 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "לאחר", "לא", "תינשא", "דלא", "תיסתריה", "לביתיה"]
def context6ap1 : List String := ["מי", "קא", "רמינן", "לה", "עליה", "בעל", "כרחיה"]


def objection (risk imposed : Bool) := risk && imposed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context5bp10.drop 3).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((context5bp11.drop 2).take 1 = ["אביי"]) else
  false

theorem commonPremise (r i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (context5bp10.drop 16).take 5 = ["ואת", "אמרת", "תתייבם", "נמי", "יבומי"] ∧
     (context5bp11.drop 3).take 5 = ["אלא", "מעתה", "לאחר", "לא", "תינשא"] ∧
     (words.drop 0).take 2 = ["אמר", "ליה"]) ∧
    (objection r true = objection r i ↔ r = false ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem limitsOfReply (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (context6ap1.drop 0).take 7 = ["מי", "קא", "רמינן", "לה", "עליה", "בעל", "כרחיה"] ∧
     (words.drop 0).take 2 = ["אמר", "ליה"]) ∧
    (objection r true ≠ objection r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnImposedOrChosenMarriage
