import VerifiedTalmud.Catalog
/-! 10b:5–6. The flag says whether the area is crowded. The sides of the public domain. -/
namespace Talmud.FourCubitsBesideThePublic
open Catalog

def paragraph5 : List String := ["והא", "בכל", "מקום", "קאמר"]
def paragraph6 : List String := ["כל", "מקום", "לאתויי", "צידי", "רשות", "הרבים"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquires3323 (crowded : Bool) : Bool := !crowded

theorem textualCase  :
    ((words.drop 0).take 4 = ["והא", "בכל", "מקום", "קאמר"]) ∧
    (acquires3323 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["כל", "מקום", "לאתויי", "צידי", "רשות", "הרבים"]) ∧
    (acquires3323 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCubitsBesideThePublic
