import VerifiedTalmud.Catalog
/-! 50a:4–7. Order the columns burnt, sin and guilt. Use atonement in the sense of the specific objection in this paragraph. The shared property missing from the target is male-only status for the individual sin offering and communal availability for the guilt offering. -/
namespace Talmud.ThreePairsForTheNorthernRequirement
open Catalog

def paragraph4 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי"]
def paragraph5 : List String := ["מהי", "תיתי", "לא", "נכתוב", "רחמנא", "עולה", "ותיתי", "מחטאת", "ואשם", "מה", "להנך", "שכן", "מכפרין"]
def paragraph6 : List String := ["לא", "נכתוב", "רחמנא", "בחטאת", "ותיתי", "מהנך", "מה", "להנך", "שכן", "זכרים"]
def paragraph7 : List String := ["לא", "נכתוב", "באשם", "ותיתי", "מהנך", "מה", "להנך", "שכן", "ישנן", "בציבור", "כביחיד"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev blocks (first second target : Bool) := first && second && !target
abbrev atones := [false,true,true]
abbrev maleOnly := [true,false,true]
abbrev communal := [true,true,false]

theorem textualCase  :
    ((words.drop 4).take 3 = ["תיתי", "חדא", "מתרתי"] ∧
     (words.drop 13).take 7 = ["ותיתי", "מחטאת", "ואשם", "מה", "להנך", "שכן", "מכפרין"]) ∧
    (blocks atones[1]! atones[2]! atones[0]! = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["לא", "נכתוב", "רחמנא", "בחטאת"] ∧
     (words.drop 28).take 2 = ["שכן", "זכרים"] ∧
     (words.drop 30).take 3 = ["לא", "נכתוב", "באשם"] ∧
     (words.drop 37).take 4 = ["שכן", "ישנן", "בציבור", "כביחיד"]) ∧
    (blocks maleOnly[0]! maleOnly[2]! maleOnly[1]! = true ∧ blocks communal[0]! communal[1]! communal[2]! = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePairsForTheNorthernRequirement
