import VerifiedTalmud.Catalog
/-! 10a:1–2. The flag says whether a side of a side. Asked. -/
namespace Talmud.SidesAndSidesOfSides
open Catalog

def paragraph1 : List String := ["(דהא", "כתב", "על", "דם", "האשם)", "חד", "להכשיר", "צדדין", "וחד", "לפסול", "צידי", "צדדין"]
def paragraph2 : List String := ["(ויקרא", "יד,", "יז)", "על", "דם", "האשם", "על", "מקום", "דם", "האשם", "למאי", "אתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4018 (sideOfSide : Bool) : Bool := !sideOfSide

theorem textualCase  :
    ((words.drop 5).take 7 = ["חד", "להכשיר", "צדדין", "וחד", "לפסול", "צידי", "צדדין"]) ∧
    (valid4018 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["על", "מקום", "דם", "האשם", "למאי", "אתו"]) ∧
    (valid4018 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SidesAndSidesOfSides
