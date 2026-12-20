import VerifiedTalmud.Catalog
/-! 62b:3. Assume the agent has taken the instrument. Compare an express request to receive with a request to take for her. In this view both can make receipt final under the same qualification. Retain the preceding case of a husband who directs delivery alone. Only where this qualification is absent does admitting the take formulation change whether retraction remains open. -/
namespace Talmud.TakeForMeAsReceipt
open Catalog

def words : List String := ["רשב\"ג", "אומר", "אף", "האומרת", "טול", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור:"]
def context62bp1 : List String := ["מתני׳", "האומר", "התקבל", "גט", "זה", "לאשתי", "או", "הולך", "גט", "זה", "לאשתי", "אם", "רצה", "לחזור", "יחזור", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור"]
def context62bp2 : List String := ["לפיכך", "אם", "אמר", "לו", "הבעל", "אי", "איפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה", "אם", "רצה", "לחזור", "יחזור"]


def finalReceipt (takeWording includesTake deliveryOnly : Bool) :=
  (!takeWording || includesTake) && !deliveryOnly

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem wording (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context62bp1.drop 15).take 5 = ["האשה", "שאמרה", "התקבל", "לי", "גיטי"] ∧
     (words.drop 2).take 5 = ["אף", "האומרת", "טול", "לי", "גיטי"] ∧
     (words.drop 7).take 5 = ["אם", "רצה", "לחזור", "לא", "יחזור:"]) ∧
    (finalReceipt true true d = finalReceipt false true d ∧ finalReceipt false true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem qualification (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context62bp2.drop 9).take 4 = ["אלא", "הולך", "ותן", "לה"] ∧
     (words.drop 4).take 8 = ["טול", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור:"]) ∧
    (finalReceipt true true d ≠ finalReceipt true false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TakeForMeAsReceipt
