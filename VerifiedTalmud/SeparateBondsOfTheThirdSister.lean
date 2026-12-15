import VerifiedTalmud.Catalog
/-! 26b:6–7. Reuven and Shimon are example brothers who previously performed halitza with different sisters. For the third, each act removes only its own bond. Coordinates record the two outstanding bonds after the indicated acts. -/
namespace Talmud.SeparateBondsOfTheThirdSister
open Catalog

def paragraph6 : List String := ["נפלה", "חדא", "חלץ", "לה", "ראובן", "נפלה", "אידך", "חלץ", "לה", "שמעון"]
def paragraph7 : List String := ["נפלה", "אידך", "חלץ", "לה", "האי", "מפקע", "זיקתו", "חלץ", "לה", "האי", "מפקע", "זיקתו"]

def words : List String := paragraph6 ++ paragraph7
abbrev bondsLeft (first second : Bool) := (!first,!second)

theorem textualCase  :
    ((words.drop 2).take 3 = ["חלץ", "לה", "ראובן"] ∧
     (words.drop 7).take 3 = ["חלץ", "לה", "שמעון"] ∧
     (words.drop 12).take 5 = ["חלץ", "לה", "האי", "מפקע", "זיקתו"]) ∧
    (bondsLeft true false = (false,true) ∧ bondsLeft false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 10).take 12 = ["נפלה", "אידך", "חלץ", "לה", "האי", "מפקע", "זיקתו", "חלץ", "לה", "האי", "מפקע", "זיקתו"]) ∧
    (bondsLeft a b = (false,false) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SeparateBondsOfTheThirdSister
