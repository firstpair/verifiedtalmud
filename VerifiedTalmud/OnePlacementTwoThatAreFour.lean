import VerifiedTalmud.Catalog
/-! 89a:11–12. Two placements on opposite corners each reach two sides, four in all; the Paschal lamb has one placement. Any offering of the outer altar atones once one placement is made, so a single placement would suit either offering. -/
namespace Talmud.OnePlacementTwoThatAreFour
open Catalog

def paragraph11 : List String := ["אלא", "משום", "מתנות", "דאילו", "פסח", "מתנה", "אחת", "ואילו", "שלמים", "שתים", "שהן", "ד'"]
def paragraph12 : List String := ["מאי", "נפקא", "מינה", "והא", "תנן", "כל", "הניתנין", "על", "מזבח", "החיצון", "שנתנן", "במתן", "אחת", "כפר"]

def words : List String := paragraph11 ++ paragraph12
abbrev surfaces (placements perPlacement : Nat) : Nat := placements * perPlacement
abbrev atoned (placements : Nat) : Prop := 1 ≤ placements

theorem textualCase (k : Nat) :
    ((words.drop 8).take 4 = ["שלמים", "שתים", "שהן", "ד'"]) ∧
    (surfaces 2 k = 4 ↔ k = 2) := by
  refine ⟨by decide, ?_⟩
  unfold surfaces
  omega

theorem consequence (n : Nat) :
    ((words.drop 22).take 4 = ["שנתנן", "במתן", "אחת", "כפר"]) ∧
    (atoned n ↔ n ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold atoned
  omega

end Talmud.OnePlacementTwoThatAreFour
