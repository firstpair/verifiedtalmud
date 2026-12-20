import VerifiedTalmud.Catalog
import VerifiedTalmud.EssentialInnerApplications
/-! 39b:3, 39b:4–5. Compare the baraita’s allowance for omitted laying of hands or pouring the remainder with a hypothetical rule requiring both as well as full sprinkling. Take the indispensability distinction as the baraita’s premise. Apply the two counts already formalized for the interior rites. Neither deficit is excused by the two dispensations. -/
namespace Talmud.WhatAnOmissionPrevents
open Catalog

def paragraph3 : List String := ["וכפר", "אף", "על", "פי", "שלא", "סמך", "ונסלח", "אף", "על", "פי", "שלא", "נתן", "שירים"]
def paragraph4 : List String := ["ומה", "ראית", "לפסול", "בהזאות", "ולהכשיר", "בסמיכה", "ושירים"]
def paragraph5 : List String := ["אמרת", "פוסל", "בהזאות", "שמעכבות", "בכל", "מקום", "ומכשיר", "אני", "בסמיכה", "ושירים", "שאין", "מעכבות", "בכל", "מקום"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def strict (complete leaned remainder : Bool) := complete && leaned && remainder

theorem twoOmissions (c l r : Bool) :
    ((words.drop 1).take 5 = ["אף", "על", "פי", "שלא", "סמך"] ∧
     (words.drop 7).take 6 = ["אף", "על", "פי", "שלא", "נתן", "שירים"]) ∧
    (strict c l r ≠ c ↔ c = true ∧ (l = false ∨ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> cases r <;> decide

theorem whySprinklings (s f : Nat) :
    ((words.drop 15).take 5 = ["לפסול", "בהזאות", "ולהכשיר", "בסמיכה", "ושירים"] ∧
     (words.drop 23).take 3 = ["שמעכבות", "בכל", "מקום"]) ∧
    (s < 7 ∨ f < 4 → EssentialInnerApplications.complete s f = false) := by
  refine ⟨by decide, ?_⟩
  simp [EssentialInnerApplications.complete] <;> omega

end Talmud.WhatAnOmissionPrevents
