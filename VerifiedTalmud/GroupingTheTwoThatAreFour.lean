import VerifiedTalmud.Catalog
/-! 3a:3–5. Model the stated explanation by combining textual adjacency with a shared sliding-scale offering. The other sets follow the initial pair. Use abstract lengths. In the stated case awareness has fewer details and is completed first. -/
namespace Talmud.GroupingTheTwoThatAreFour
open Catalog

def paragraph3 : List String := ["מאי", "שנא", "הכא", "דתני", "להו", "לכולהו", "ומאי", "שנא", "גבי", "יציאות", "שבת", "ומראות", "נגעים", "דלא", "קתני", "להו", "לכולהו"]
def paragraph4 : List String := ["אמרי", "שבועות", "וידיעות", "הטומאה", "דגבי", "הדדי", "כתיבין", "ודמיין", "אהדדי", "בקרבן", "עולה", "ויורד", "תני", "להו", "גבי", "הדדי", "ואיידי", "דתנא", "תרתי", "תנא", "כולהו"]
def paragraph5 : List String := ["פתח", "בשבועות", "ומפרש", "ידיעות", "הטומאה", "איידי", "דזוטרין", "מילייהו", "פסיק", "שרי", "להו", "והדר", "תני", "שבועות", "דנפישן", "מילייהו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev pairTogether (adjacent sameOffering : Bool) := adjacent && sameOffering
abbrev firstExplained (oaths awareness : Nat) := if awareness < oaths then "awareness" else "oaths"

theorem textualCase (a s : Bool) :
    ((words.drop 0).take 6 = ["מאי", "שנא", "הכא", "דתני", "להו", "לכולהו"] ∧
     (words.drop 18).take 11 = ["שבועות", "וידיעות", "הטומאה", "דגבי", "הדדי", "כתיבין", "ודמיין", "אהדדי", "בקרבן", "עולה", "ויורד"]) ∧
    (pairTogether a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (a o : Nat) :
    ((words.drop 38).take 5 = ["פתח", "בשבועות", "ומפרש", "ידיעות", "הטומאה"] ∧
     (words.drop 43).take 11 = ["איידי", "דזוטרין", "מילייהו", "פסיק", "שרי", "להו", "והדר", "תני", "שבועות", "דנפישן", "מילייהו"]) ∧
    (a < o → firstExplained o a = "awareness") := by
  refine ⟨by decide, ?_⟩
  intro h; simp [firstExplained,h]

end Talmud.GroupingTheTwoThatAreFour
