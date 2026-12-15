import VerifiedTalmud.Catalog
/-! 58a:15–16. Count the garments mentioned in the narrative up to the change of actor. Track the sequence of actions separately from the status of the torn garment afterward. -/
namespace Talmud.TheSeventhGarmentInTheAccount
open Catalog

def paragraph15 : List String := ["שנתעלל", "בה", "שבאי", "כל", "הלילה", "למחר", "הלבישה", "שבעה", "חלוקים", "והוציאה", "למוכרה", "בא", "אדם", "אחד", "שהיה", "מכוער", "ביותר", "אמר", "לו", "הראני", "את", "יופיה", "אמר", "לו", "ריקא", "אם", "אתה", "רוצה", "ליקח", "קח", "שאין", "כיופיה", "בכל", "העולם", "כולו"]
def paragraph16 : List String := ["אמר", "לו", "אף", "על", "פי", "כן", "הפשיטה", "ששה", "חלוקים", "ושביעי", "קרעתה", "ונתפלשה", "באפר", "אמרה", "לפניו", "רבונו", "של", "עולם", "אם", "עלינו", "לא", "חסת", "על", "קדושת", "שמך", "הגבור", "למה", "לא", "תחוס"]

def words : List String := paragraph15 ++ paragraph16
abbrev initial := 7
abbrev removed := 6

theorem textualCase (remaining : Nat) :
    ((words.drop 5).take 4 = ["למחר", "הלבישה", "שבעה", "חלוקים"] ∧
     (words.drop 41).take 3 = ["הפשיטה", "ששה", "חלוקים"]) ∧
    (removed + remaining = initial ↔ remaining = 1) := by
  refine ⟨by decide, ?_⟩
  unfold removed initial
  omega

theorem consequence  :
    ((words.drop 41).take 7 = ["הפשיטה", "ששה", "חלוקים", "ושביעי", "קרעתה", "ונתפלשה", "באפר"]) ∧
    (removed + 1 = 7 ∧ removed + 1 = initial) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSeventhGarmentInTheAccount
