import VerifiedTalmud.Catalog
/-! 112a:12–14. The first flag says the husband belongs to her father’s tribe, the second that he also belongs to her mother’s tribe. Rav Yeimar argues that if the inheritance is not regarded as already transferred, a husband from her father’s tribe alone still moves land she inherited from her mother out of her mother’s tribe. She marries a man whose father is of her father’s tribe and whose mother is of her mother’s tribe; only when both hold is nothing transferred. -/
namespace Talmud.InheritanceBetweenMothersAndFathersTribes
open Catalog

def paragraph12 : List String := ["א\"ל", "רב", "יימר", "לרב", "אשי", "אי", "אמרת", "בשלמא", "שכבר", "הוסבה", "היינו", "דמתוקמא", "קרא", "בין", "בסבת", "הבן", "בין", "בסבת", "הבעל"]
def paragraph13 : List String := ["אלא", "אי", "אמרת", "לא", "אמרינן", "שכבר", "הוסבה", "כי", "מינסבא", "לאחד", "ממשפחת", "מטה", "אביה", "מאי", "הוה", "הא", "מתעקרא", "נחלה", "משבטא", "דאימא", "לשבטא", "דאבא"]
def paragraph14 : List String := ["דמנסבינן", "לה", "לגברא", "דאבוהי", "משבטא", "דאבוה", "ואימיה", "משבטא", "דאימה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev transfers (husbandFatherTribe husbandMotherTribe : Bool) : Bool := !(husbandFatherTribe && husbandMotherTribe)

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 1).take 2 = ["רב", "יימר"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 7 = ["הא", "מתעקרא", "נחלה", "משבטא", "דאימא", "לשבטא", "דאבא"]) ∧
    (transfers true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 6 = ["דמנסבינן", "לה", "לגברא", "דאבוהי", "משבטא", "דאבוה"]) ∧
    (transfers f m = false ↔ (f = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.InheritanceBetweenMothersAndFathersTribes
