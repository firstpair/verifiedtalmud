import VerifiedTalmud.Catalog
/-! 13b:5–7. Rava’s case separates the injured eater from the owner seeking atonement. The rejected argument assigns the bread by consumption. The reply assigns it by ownership. For this direction of damage, take loss to be the amount otherwise due. Apply only the property qualification in this Mishnah. The later exemption is the excluded instance of the general clause. -/
namespace Talmud.BreadAndTheScopeOfDamages
open Catalog

def paragraph5 : List String := ["הא", "נמי", "פשיטא", "מהו", "דתימא", "כיון", "דלחם", "הכשירא", "דזבח", "הוא", "לימא", "ליה", "את", "אכלת", "בשר", "ואנא", "אייתי", "לחם", "קמ\"ל", "דלחם", "חיובא", "דבעלים", "הוא:"]
def paragraph6 : List String := ["נכסים", "שהן", "של", "בני", "ברית:"]
def paragraph7 : List String := ["למעוטי", "מאי", "אי", "למעוטי", "דעובד", "כוכבים", "הא", "קתני", "לה", "לקמן", "שור", "של", "ישראל", "שנגח", "שור", "של", "עובד", "כוכבים", "פטור", "תנא", "והדר", "מפרש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def context13bp2 : List String := ["אמר", "רבא", "תודה", "שהזיקה", "גובה", "מבשרה", "ואינו", "גובה", "מלחמה"]
def context13bp4 : List String := ["סיפא", "אצטריך", "ליה", "ניזק", "אוכל", "בשר", "ומתכפר", "מביא", "לחם"]
def supplies (followsEating owner eater : Bool) := if followsEating then eater else owner
def withinClause (covenant : Bool) (loss : Nat) := if covenant then loss else 0
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context13bp2.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (owner eater : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["כיון", "דלחם", "הכשירא", "דזבח", "הוא"] ∧
     (words.drop 19).take 4 = ["דלחם", "חיובא", "דבעלים", "הוא:"]) ∧
    (((context13bp4.drop 3).take 6 = ["ניזק", "אוכל", "בשר", "ומתכפר", "מביא", "לחם"]) ∧ (supplies true owner eater ≠ supplies false owner eater ↔ owner ≠ eater)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases owner <;> cases eater <;> decide

theorem consequence (c : Bool) (loss : Nat) :
    ((words.drop 23).take 5 = ["נכסים", "שהן", "של", "בני", "ברית:"] ∧
     (words.drop 38).take 9 = ["שור", "של", "ישראל", "שנגח", "שור", "של", "עובד", "כוכבים", "פטור"] ∧
     (words.drop 47).take 3 = ["תנא", "והדר", "מפרש"]) ∧
    (withinClause false loss = 0 ∧ (withinClause c loss = 0 ↔ c = false ∨ loss = 0)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [withinClause]

end Talmud.BreadAndTheScopeOfDamages
