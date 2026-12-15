import VerifiedTalmud.Catalog
/-! 59b:18–20. Model suspicion about the second reader. Here a disqualified descendant could still fill the ordinary Israelite place. A disqualified priest does not thereby become a Levite. Compare the two proposed explanations of the second call. -/
namespace Talmud.ConsecutiveReadersAndLineageSuspicion
open Catalog

def paragraph18 : List String := ["מ\"ש", "לוי", "אחר", "לוי", "דאיכא", "פגם", "שניהם", "דאמרי", "חד", "מינייהו", "לאו", "לוי", "הוא", "כהן", "אחר", "כהן", "נמי", "אמרי", "חד", "מינייהו", "לאו", "כהן", "הוא", "כגון", "דמוחזק", "לן", "באבוה", "דהאי", "שני", "דכהן", "הוא"]
def paragraph19 : List String := ["ה\"נ", "דמוחזק", "לן", "באבוה", "דהאי", "שני", "דלוי", "הוא", "אלא", "אמרי", "ממזרת", "או", "נתינה", "נסיב", "ופסליה", "לזרעיה", "הכא", "נמי", "אמרי", "גרושה", "או", "חלוצה", "נסיב", "ואחליה", "לזרעיה"]
def paragraph20 : List String := ["סוף", "סוף", "לוי", "מי", "קא", "הוי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev suspected (knownFather defectFitsSlot : Bool) := !knownFather || defectFitsSlot

theorem textualCase (k : Bool) :
    ((words.drop 1).take 6 = ["לוי", "אחר", "לוי", "דאיכא", "פגם", "שניהם"] ∧
     (words.drop 32).take 7 = ["דמוחזק", "לן", "באבוה", "דהאי", "שני", "דלוי", "הוא"] ∧
     (words.drop 39).take 6 = ["אלא", "אמרי", "ממזרת", "או", "נתינה", "נסיב"]) ∧
    (suspected k true = true ∧ suspected k false = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 47).take 7 = ["הכא", "נמי", "אמרי", "גרושה", "או", "חלוצה", "נסיב"] ∧
     (words.drop 56).take 6 = ["סוף", "סוף", "לוי", "מי", "קא", "הוי"]) ∧
    (suspected k true ≠ suspected k false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ConsecutiveReadersAndLineageSuspicion
