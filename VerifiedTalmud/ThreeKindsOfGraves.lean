import VerifiedTalmud.Catalog
/-! 47b:11–13. A found grave may be emptied, and its place is pure and may be used. Each flag here marks the grave named. It may be emptied and its place is pure, but its place may not be used; a known grave, by contrast, may not be emptied. -/
namespace Talmud.ThreeKindsOfGraves
open Catalog

def paragraph11 : List String := ["תא", "שמע", "נמצא", "אתה", "אומר", "שלש", "קברות", "הן", "קבר", "הנמצא", "קבר", "הידוע", "קבר", "המזיק", "את", "הרבים", "קבר", "הנמצא", "מותר", "לפנותו", "פינהו", "מקומו", "טהור", "ומותר", "בהנאה"]
def paragraph12 : List String := ["קבר", "הידוע", "אסור", "לפנותו", "פינהו", "מקומו", "טמא", "ואסור", "בהנאה"]
def paragraph13 : List String := ["קבר", "המזיק", "את", "הרבים", "מותר", "לפנותו", "פינהו", "מקומו", "טהור", "ואסור", "בהנאה", "הכא", "נמי", "בקבר", "בנין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev graveKinds : Nat := 3
abbrev mayRemove (known : Bool) : Bool := !known
abbrev benefitAllowed (found : Bool) : Bool := found

theorem textualCase  :
    ((words.drop 16).take 4 = ["קבר", "הנמצא", "מותר", "לפנותו"]) ∧
    (mayRemove false = true ∧ benefitAllowed true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["קבר", "המזיק", "את", "הרבים", "מותר", "לפנותו"]) ∧
    (mayRemove false = true ∧ benefitAllowed false = false ∧ mayRemove true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeKindsOfGraves
