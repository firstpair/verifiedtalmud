import VerifiedTalmud.Catalog
/-! 21a:14. Count a single step for delivery of the carrier, zero for a proposed separation that cannot be used, and two for separation followed by delivery. Distinguish the bodily case from an object with a detachable part. The clause on possible writing surfaces leads to the question about a horn. Even when detachment is possible it adds an act between writing and delivery, contrary to the reading given in the answer. -/
namespace Talmud.WritingAndTheRemainingAct
open Catalog

def words : List String := ["על", "העלה", "של", "זית", "וכו'.", "בשלמא", "יד", "דעבד"]

def context21bp1 : List String := ["לא", "אפשר", "למקצייה", "אלא", "קרן", "של", "פרה", "ליקצייה", "וליתביה", "לה"]
def context21bp2 : List String := ["אמר", "קרא", "(דברים", "כד,", "א)", "וכתב", "ונתן", "לה", "מי", "שאינו", "מחוסר", "אלא", "כתיבה", "ונתינה", "יצא", "זה", "שמחוסר", "כתיבה", "קציצה", "ונתינה:"]
def remaining (canDetach mustDetach : Bool) := if mustDetach then (if canDetach then 2 else 0) else 1

theorem textualCase (canDetach : Bool) :
    ((words.drop 5).take 3 = ["בשלמא", "יד", "דעבד"]) ∧
    (((context21bp1.drop 0).take 3 = ["לא", "אפשר", "למקצייה"] ∧ (context21bp1.drop 3).take 7 = ["אלא", "קרן", "של", "פרה", "ליקצייה", "וליתביה", "לה"]) ∧ (remaining false true = 0 ∧ remaining canDetach false = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases canDetach <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["על", "העלה", "של", "זית"]) ∧
    (((context21bp1.drop 3).take 7 = ["אלא", "קרן", "של", "פרה", "ליקצייה", "וליתביה", "לה"] ∧ (context21bp2.drop 14).take 6 = ["יצא", "זה", "שמחוסר", "כתיבה", "קציצה", "ונתינה:"]) ∧ (remaining true true = 2 ∧ remaining true true ≠ remaining true false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WritingAndTheRemainingAct
