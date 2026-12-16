import VerifiedTalmud.Catalog
/-! 69b:7. For an animal earning its keep, each receives half of the appreciation. Assume divisible units. The two stated local customs select immediate division or further rearing. -/
namespace Talmud.ProductiveAnimalsAndLocalPractice
open Catalog

def words : List String := ["מתני׳", "שמין", "פרה", "וחמור", "וכל", "דבר", "שהוא", "עושה", "ואוכל", "למחצה", "מקום", "שנהגו", "לחלוק", "את", "הולדות", "מיד", "חולקין", "מקום", "שנהגו", "לגדל", "יגדילו"]

abbrev share516 (half : Nat) := (half, half)
abbrev divide516 (raiseFirst : Bool) := !raiseFirst

theorem textualCase (h : Nat) :
    ((words.drop 4).take 6 = ["וכל", "דבר", "שהוא", "עושה", "ואוכל", "למחצה"]) ∧
    ((share516 h).1 + (share516 h).2 = 2*h ∧ (share516 h).1 = (share516 h).2) := by
  refine ⟨by decide, ?_⟩
  simp <;> omega

theorem consequence (r : Bool) :
    ((words.drop 10).take 11 = ["מקום", "שנהגו", "לחלוק", "את", "הולדות", "מיד", "חולקין", "מקום", "שנהגו", "לגדל", "יגדילו"]) ∧
    (divide516 r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ProductiveAnimalsAndLocalPractice
