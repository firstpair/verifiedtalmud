import VerifiedTalmud.Catalog
/-! 11a:19–20. Close to spoiling, after it has sat a while. Rav reports it; Adda the fisherman has no catalog entry and is unnamed. Drink 0 is water (better than beer), as Rav reports from Adda. -/
namespace Talmud.AddaTheFishermanOnFish
open Catalog

def paragraph19 : List String := ["אמר", "רב", "אמר", "לי", "אדא", "ציידא", "כוורא", "סמוך", "למיסרחיה", "מעלי", "ואמר", "רב", "אמר", "לי", "אדא", "ציידא", "כוורא", "טווייא", "באחוה", "אסוקיה", "באבוה", "מיכלי", "בבריה", "אשתי", "עליה", "אבוה"]
def paragraph20 : List String := ["ואמר", "רב", "אמר", "לי", "אדא", "ציידא", "כוורא", "תחלי", "וחלבא", "ליטעון", "גופא", "ולא", "ליטעון", "פוריא", "ואמר", "רב", "אמר", "לי", "אדא", "ציידא", "כוורא", "תחלי", "וחלבא", "מיא", "ולא", "שיכרא", "שיכרא", "ולא", "חמרא:"]

def words : List String := paragraph19 ++ paragraph20
abbrev best (nearSpoiling : Bool) (days : Nat) : Bool := nearSpoiling && decide (0 < days)
abbrev drink (fish : Bool) : Nat := if fish then 0 else 1
abbrev reporter : Person := «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["כוורא", "סמוך", "למיסרחיה", "מעלי"]) ∧
    (reporter = «rav» ∧ best true 1 = true ∧ best false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 49).take 6 = ["מיא", "ולא", "שיכרא", "שיכרא", "ולא", "חמרא:"]) ∧
    (drink true = 0 ∧ drink false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddaTheFishermanOnFish
