import VerifiedTalmud.Catalog
/-! 21b:1–2. Compare the same writing and transfer with or without a required intervening act of cutting. Test the sequence requirement alone, leaving other legal conditions fixed. -/
namespace Talmud.WritingAndDeliveryWithoutInterveningCut
open Catalog

def paragraph1 : List String := ["לא", "אפשר", "למקצייה", "אלא", "קרן", "של", "פרה", "ליקצייה", "וליתביה", "לה"]
def paragraph2 : List String := ["אמר", "קרא", "(דברים", "כד,", "א)", "וכתב", "ונתן", "לה", "מי", "שאינו", "מחוסר", "אלא", "כתיבה", "ונתינה", "יצא", "זה", "שמחוסר", "כתיבה", "קציצה", "ונתינה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev directDelivery (written cut delivered : Bool) := written && !cut && delivered

theorem textualCase (w d : Bool) :
    ((words.drop 4).take 6 = ["קרן", "של", "פרה", "ליקצייה", "וליתביה", "לה"] ∧
     (words.drop 24).take 6 = ["יצא", "זה", "שמחוסר", "כתיבה", "קציצה", "ונתינה:"]) ∧
    (directDelivery w false d ≠ directDelivery w true d ↔ w = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (w d : Bool) :
    ((words.drop 15).take 9 = ["וכתב", "ונתן", "לה", "מי", "שאינו", "מחוסר", "אלא", "כתיבה", "ונתינה"]) ∧
    (directDelivery w false d = false ↔ w = false ∨ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.WritingAndDeliveryWithoutInterveningCut
