import VerifiedTalmud.Catalog
/-! 15b:13–14. Fix the reported permissive outcome and test for the conflict between certain initial presence and uncertain removal. Leave the unfinished replacement wording open. Lack of certainty about entry does not establish nonentry. -/
namespace Talmud.CertaintyInThePitObjection
open Catalog

def paragraph13 : List String := ["והא", "הכא", "דודאי", "הטילה", "נפל", "ספק", "גררוהו", "ספק", "לא", "גררוהו", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]
def paragraph14 : List String := ["לא", "תימא", "הטילה", "נפל", "לבור", "אלא", "אימא"]

def words : List String := paragraph13 ++ paragraph14
abbrev challenges (certainEntry removalCertain : Bool) := certainEntry && !removalCertain

theorem textualCase (e : Bool) :
    ((words.drop 2).take 8 = ["דודאי", "הטילה", "נפל", "ספק", "גררוהו", "ספק", "לא", "גררוהו"] ∧
     (words.drop 10).take 5 = ["וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]) ∧
    (challenges e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 15).take 7 = ["לא", "תימא", "הטילה", "נפל", "לבור", "אלא", "אימא"]) ∧
    (challenges false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CertaintyInThePitObjection
