import VerifiedTalmud.Catalog
/-! 7a:6–8. The flags record whether the source, when definite, defiles non-sacred food and whether the present case is a doubt. Only a source that definitely defiles non-sacred food had its doubt decreed. The flags record whether the source definitely defiles non-sacred food and whether a decree was made for its doubt. The objection holds exactly when Abaye’s rule would demand a decree that was not made. -/
namespace Talmud.DoubtOfUntithedDough
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "כל", "שודאי", "מטמא", "חולין", "גזרו", "על", "ספקו", "משום", "חולין", "הטבולין", "לחלה", "והאי", "טבול", "יום", "כיון", "דלא", "מטמא", "ודאי", "חולין", "לא", "גזרו", "עליו", "משום", "חולין", "הטבולין", "לחלה"]
def paragraph7 : List String := ["והא", "מעת", "לעת", "שבנדה", "דודאי", "מטמא", "חולין", "ולא", "גזרו", "על", "ספקה", "משום", "חולין", "הטבולין", "לחלה"]
def paragraph8 : List String := ["דאמר", "מר", "קבלה", "מיניה", "רב", "שמואל", "בר", "רב", "יצחק", "בחולין", "שנעשו", "על", "טהרת", "קדש", "ולא", "בחולין", "שנעשו", "על", "טהרת", "תרומה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev decreed (definiteDefiles doubt : Bool) := definiteDefiles && doubt
abbrev objection (definiteDefiles decreeMade : Bool) := definiteDefiles && !decreeMade

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 47).take 5 = ["רב", "שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (d u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 2).take 7 = ["כל", "שודאי", "מטמא", "חולין", "גזרו", "על", "ספקו"]) ∧
    (decreed d u = true ↔ d = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases u <;> decide

theorem consequence (d m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 28).take 7 = ["והא", "מעת", "לעת", "שבנדה", "דודאי", "מטמא", "חולין"]) ∧
    (objection d m = true ↔ (decreed d true = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.DoubtOfUntithedDough
