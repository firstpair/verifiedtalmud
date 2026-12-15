import VerifiedTalmud.Catalog
/-! 80a:3. Represent only the paired endpoint premise used here. The subsequent discussion distinguishes a condition affecting one organ. Model a history as three Boolean observations. The decision to disregard the possibility is an inferential rule, with both middle values compatible with the endpoint data. -/
namespace Talmud.ContinuityAndTheExtentOfImpairment
open Catalog

def words : List String := ["וליחוש", "שמא", "הבריא", "בינתים", "כיון", "דתחלתו", "וסופו", "לקוי", "לא", "חיישינן"]

abbrev inference68 (start finish : Bool) := start && finish

theorem textualCase (a b : Bool) :
    ((words.drop 0).take 4 = ["וליחוש", "שמא", "הבריא", "בינתים"] ∧
     (words.drop 4).take 6 = ["כיון", "דתחלתו", "וסופו", "לקוי", "לא", "חיישינן"]) ∧
    (inference68 a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m : Bool) :
    ((words.drop 1).take 3 = ["שמא", "הבריא", "בינתים"] ∧
     (words.drop 5).take 5 = ["דתחלתו", "וסופו", "לקוי", "לא", "חיישינן"]) ∧
    (inference68 true true = true ∧ ((true,m,true) : Bool × Bool × Bool) ≠ (true,!m,true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ContinuityAndTheExtentOfImpairment
