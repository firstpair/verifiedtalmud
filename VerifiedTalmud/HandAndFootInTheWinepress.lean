import VerifiedTalmud.Catalog
/-! 56b:4–5. Assume treading occurs. Model hand contact separately from counting foot contact as libation. Keep the proposed treatment of foot contact variable. The subsequent report of Shmuel’s delay does not specify his conclusion here. -/
namespace Talmud.HandAndFootInTheWinepress
open Catalog

def paragraph4 : List String := ["ההוא", "ינוקא", "דתנא", "עבודת", "כוכבים", "בשית", "שני", "בעו", "מיניה", "מהו", "לדרוך", "עם", "העובד", "כוכבים", "בגת", "אמר", "להו", "דורכין", "עם", "העובד", "כוכבים", "בגת", "והא", "קא", "מנסך", "בידיה", "דציירנא", "להו", "לידיה", "והא", "קא", "מנסך", "ברגל", "ניסוך", "דרגל", "לא", "שמיה", "ניסוך"]
def paragraph5 : List String := ["ההוא", "עובדא", "דהוה", "בנהרדעא", "דדשו", "ישראל", "ועובד", "כוכבים", "לההוא", "חמרא", "ושהייה", "שמואל", "תלתא", "ריגלי", "מ\"ט", "אילימא", "משום", "דקסבר"]

def words : List String := paragraph4 ++ paragraph5
abbrev objection (handContact footCounts : Bool) := handContact || footCounts

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 49).take 1 = ["שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 7 = ["והא", "קא", "מנסך", "בידיה", "דציירנא", "להו", "לידיה"] ∧
     (words.drop 33).take 5 = ["ניסוך", "דרגל", "לא", "שמיה", "ניסוך"]) ∧
    (objection h false = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 3 = ["דציירנא", "להו", "לידיה"] ∧
     (words.drop 33).take 5 = ["ניסוך", "דרגל", "לא", "שמיה", "ניסוך"] ∧
     (words.drop 48).take 4 = ["ושהייה", "שמואל", "תלתא", "ריגלי"]) ∧
    (objection false f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HandAndFootInTheWinepress
