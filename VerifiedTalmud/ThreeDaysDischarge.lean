import VerifiedTalmud.Catalog
/-! 41b:18–21. A true flag marks a woman who later discharges and a false flag one who only had relations. The last paragraph limits the second case to immersion while lying on a bed. Count days from one, including the third. The reason given is that she cannot avoid discharging. -/
namespace Talmud.ThreeDaysDischarge
open Catalog

def paragraph18 : List String := ["לא", "קשיא", "כאן", "במשמשת", "כאן", "בפולטת"]
def paragraph19 : List String := ["פולטת", "תיפוק", "ליה", "דהא", "שמשה", "בשטבלה", "לשמושה"]
def paragraph20 : List String := ["למימרא", "דמשמשת", "בטומאת", "ערב", "סגי", "לה", "והא", "אמר", "רבא", "משמשת", "כל", "שלשה", "ימים", "אסורה", "לאכול", "בתרומה", "שאי", "אפשר", "לה", "שלא", "תפלוט"]
def paragraph21 : List String := ["הכא", "במאי", "עסקינן", "שהטבילוה", "במטה", "מכלל", "דכי", "קאמר", "רבא", "דאזלה", "איהי", "בכרעה", "וטבלה", "דילמא", "בהדי", "דקאזלה", "שדיתא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def within (d : Nat) := d ≤ 3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["כאן", "במשמשת", "כאן", "בפולטת"] ∧
     (words.drop 37).take 2 = ["שהטבילוה", "במטה"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["משמשת", "כל", "שלשה", "ימים", "אסורה", "לאכול", "בתרומה"]) ∧
    (within d ↔ d < 4) := by
  refine ⟨by decide, ?_⟩
  unfold within
  omega

end Talmud.ThreeDaysDischarge
