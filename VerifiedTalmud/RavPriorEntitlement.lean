import VerifiedTalmud.Catalog
/-! 56a:10–11. Use only the second version and the inadvertent union under discussion. Married distinguishes full marriage with prior entitlement from betrothal. For Rav a change from betrothal to full marriage changes the result. For Shmuel the result stays negative. -/
namespace Talmud.RavPriorEntitlement
open Catalog

def paragraph10 : List String := ["ואיכא", "דאמרי", "מן", "האירוסין", "ד\"ה", "לא", "אכלה", "דהא", "לא", "אכלה", "בחיי", "בעל"]
def paragraph11 : List String := ["כי", "פליגי", "מן", "הנשואין", "רב", "אמר", "אוכלת", "דהא", "הות", "אכלה", "מעיקרא", "ושמואל", "אמר", "אינה", "אוכלת", "כי", "רבי", "רחמנא", "ביאת", "שוגג", "כמזיד", "לדברים", "האמורים", "בפרשה", "אבל", "לכל", "מילי", "לא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayEat (p : Person) (married : Bool) := married && decide (p = «rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 1 = ["ושמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["מן", "האירוסין", "ד\"ה", "לא", "אכלה"] ∧
     (words.drop 12).take 7 = ["כי", "פליגי", "מן", "הנשואין", "רב", "אמר", "אוכלת"]) ∧
    (mayEat «rav» m ≠ mayEat «shmuel-(amora)» m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 4 = ["דהא", "הות", "אכלה", "מעיקרא"] ∧
     (words.drop 23).take 4 = ["ושמואל", "אמר", "אינה", "אוכלת"]) ∧
    ((mayEat «rav» a ≠ mayEat «rav» b ∧ mayEat «shmuel-(amora)» a = mayEat «shmuel-(amora)» b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavPriorEntitlement
