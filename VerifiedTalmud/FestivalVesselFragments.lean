import VerifiedTalmud.Catalog
/-! 124b:14–15. Within the objection, intact utensils and pieces already treated as wood are usable. These possibilities leave only utensils broken during the festival as the disputed fragments. The before-versus-during distinction changes the result only after the utensil ceases to be intact. -/
namespace Talmud.FestivalVesselFragments
open Catalog

def paragraph14 : List String := ["מותיב", "רב", "זוטראי", "מסיקין", "בכלים", "ואין", "מסיקין", "בשברי", "כלים"]
def paragraph15 : List String := ["דנשברו", "אימת", "אילימא", "דנשברו", "מערב", "יום", "טוב", "עצים", "בעלמא", "נינהו", "אלא", "לאו", "ביום", "טוב", "וקתני", "מסיקין", "בכלים", "ואין", "מסיקים", "בשברי", "כלים"]

def words : List String := paragraph14 ++ paragraph15
abbrev fuel (intact brokenBefore : Bool) := intact || brokenBefore

theorem textualCase (i b : Bool) :
    ((words.drop 3).take 6 = ["מסיקין", "בכלים", "ואין", "מסיקין", "בשברי", "כלים"] ∧
     (words.drop 12).take 7 = ["דנשברו", "מערב", "יום", "טוב", "עצים", "בעלמא", "נינהו"]) ∧
    (fuel i b = false ↔ i = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

theorem consequence (i : Bool) :
    ((words.drop 19).take 11 = ["אלא", "לאו", "ביום", "טוב", "וקתני", "מסיקין", "בכלים", "ואין", "מסיקים", "בשברי", "כלים"]) ∧
    (fuel i true ≠ fuel i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FestivalVesselFragments
