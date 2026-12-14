import VerifiedTalmud.Catalog
/-! 62a:8–9. The two goats should be alike in appearance, height and value, and bought together; if they are not alike they are still valid. The flag marks a death after the lot was drawn. Before the lot he takes one mate for the remaining goat; after it he brings a new pair and draws lots again. -/
namespace Talmud.GoatDiedBeforeOrAfterTheLot
open Catalog

def paragraph8 : List String := ["מתני׳", "שני", "שעירי", "יום", "הכפורים", "מצותן", "שיהיו", "שניהן", "שוין", "במראה", "ובקומה", "ובדמים", "ובלקיחתן", "כאחד", "ואף", "על", "פי", "שאין", "שוין", "כשרין", "לקח", "אחד", "היום", "ואחד", "למחר", "כשרין"]
def paragraph9 : List String := ["מת", "אחד", "מהם", "אם", "עד", "שלא", "הגריל", "מת", "יקח", "זוג", "לשני", "ואם", "משהגריל", "מת", "יביא", "זוג", "אחר", "ויגריל", "עליהם", "בתחילה"]

def words : List String := paragraph8 ++ paragraph9
abbrev newPair (diedAfterLot : Bool) (goatsNeeded : Nat) : Nat := if diedAfterLot then goatsNeeded else goatsNeeded - 1

theorem textualCase  :
    ((words.drop 1).take 8 = ["שני", "שעירי", "יום", "הכפורים", "מצותן", "שיהיו", "שניהן", "שוין"]) ∧
    (newPair true 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 29).take 8 = ["אם", "עד", "שלא", "הגריל", "מת", "יקח", "זוג", "לשני"]) ∧
    (newPair d 2 = (if d then 2 else 1)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GoatDiedBeforeOrAfterTheLot
