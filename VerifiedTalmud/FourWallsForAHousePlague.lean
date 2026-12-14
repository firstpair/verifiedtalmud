import VerifiedTalmud.Catalog
/-! 164b:11–12. The number is the count of walls. Only a four-walled house becomes impure; round, two-, three- and five-sided houses do not. The numbers are the walls implied by “wall … walls” above and again below: two each. -/
namespace Talmud.FourWallsForAHousePlague
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "בית", "עגול", "דיגון", "טריגון", "פנטיגון", "אינו", "מטמא", "בנגעים", "טטריגון", "מטמא", "בנגעים"]
def paragraph12 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "למעלה", "אומר", "(ויקרא", "יד,", "לז)", "קיר", "קירות", "שתים", "למטה", "אומר", "קיר", "קירות", "שתים", "הרי", "כאן", "ארבע"]

def words : List String := paragraph11 ++ paragraph12
abbrev impureHouse (walls : Nat) : Prop := walls = 4
abbrev wallsFrom (above below : Nat) : Nat := above + below

theorem textualCase (w : Nat) :
    ((words.drop 6).take 4 = ["פנטיגון", "אינו", "מטמא", "בנגעים"]) ∧
    (w = 5 → ¬ impureHouse w) := by
  refine ⟨by decide, ?_⟩
  unfold impureHouse
  omega

theorem consequence (a b : Nat) :
    ((words.drop 31).take 3 = ["הרי", "כאן", "ארבע"]) ∧
    (a = 2 → b = 2 → impureHouse (wallsFrom a b)) := by
  refine ⟨by decide, ?_⟩
  unfold impureHouse wallsFrom
  omega

end Talmud.FourWallsForAHousePlague
