import VerifiedTalmud.Catalog
/-! 35a:13–14. The flags mark slaughter by a gentile and an improper slaughter. Either makes the animal a carcass, so naming both seems redundant. The flags mark slaughter by a gentile and Shmuel’s reading as one clause. The mishna teaches one ruling: the stomach of an animal slaughtered by a gentile is a carcass and forbidden. -/
namespace Talmud.StomachOfAGentilesSlaughter
open Catalog

def paragraph13 : List String := ["והוינן", "בה", "אטו", "דעובד", "כוכבים", "לאו", "נבלה", "היא"]
def paragraph14 : List String := ["ואמר", "שמואל", "חדא", "קתני", "קיבת", "שחיטת", "עובד", "כוכבים", "נבלה", "אסורה"]

def words : List String := paragraph13 ++ paragraph14
abbrev carcass (gentileSlaughter improperSlaughter : Bool) : Bool := gentileSlaughter || improperSlaughter
abbrev stomachForbidden (gentileSlaughter shmuelReading : Bool) : Bool := gentileSlaughter && shmuelReading

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (g i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 6 = ["אטו", "דעובד", "כוכבים", "לאו", "נבלה", "היא"]) ∧
    (carcass g i = true ↔ g = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

theorem consequence (g s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["חדא", "קתני", "קיבת", "שחיטת", "עובד", "כוכבים", "נבלה", "אסורה"]) ∧
    (stomachForbidden g s = true ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.StomachOfAGentilesSlaughter
