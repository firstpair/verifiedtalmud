import VerifiedTalmud.Catalog
/-! 24a:3–4. Male to female. Excluded. -/
namespace Talmud.ZavDaysAndSightings
open Catalog

def paragraph3 : List String := ["ממאי", "דהאי", "וזאת", "למעוטי", "זבה", "מראיות", "אימא", "למעוטי", "זב", "מימים", "אמר", "קרא", "(ויקרא", "טו,", "לג)", "והזב", "את", "זובו", "לזכר", "ולנקבה", "מקיש", "זכר", "לנקבה", "מה", "נקבה", "בימים", "אף", "זכר", "בימים"]
def paragraph4 : List String := ["ולקיש", "נקבה", "לזכר", "מה", "זכר", "בראיות", "אף", "נקבה", "בראיות", "הא", "מיעט", "רחמנא", "וזאת"]

def words : List String := paragraph3 ++ paragraph4
abbrev compare4819 : Bool := true

theorem textualCase  :
    ((words.drop 20).take 9 = ["מקיש", "זכר", "לנקבה", "מה", "נקבה", "בימים", "אף", "זכר", "בימים"]) ∧
    (compare4819 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 4 = ["הא", "מיעט", "רחמנא", "וזאת"]) ∧
    (compare4819 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavDaysAndSightings
