import VerifiedTalmud.Catalog
/-! 6b:6–7. The flag selects Rabbi Shimon’s view; the numbers count the proper walls and the handbreadths of the last wall. The Rabbis require two proper walls and a third of at least a handbreadth. Rabbi Shimon requires three proper walls and a fourth of at least a handbreadth. -/
namespace Talmud.TwoProperWallsAndAHandbreadth
open Catalog

def paragraph6 : List String := ["ושאין", "לה", "שלש", "דפנות:"]
def paragraph7 : List String := ["תנו", "רבנן", "שתים", "כהלכתן", "ושלישית", "אפילו", "טפח", "ר\"ש", "אומר", "שלש", "כהלכתן", "ורביעית", "אפילו", "טפח"]

def words : List String := paragraph6 ++ paragraph7
abbrev fullWallsNeeded (shimonView : Bool) : Nat := if shimonView then 3 else 2
abbrev sukkaFit (shimonView : Bool) (fullWalls extraHandbreadths : Nat) : Bool := fullWallsNeeded shimonView ≤ fullWalls && 1 ≤ extraHandbreadths

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["ר\"ש", "אומר", "שלש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["ושאין", "לה", "שלש", "דפנות:"]) ∧
    (sukkaFit false 2 1 = true ∧ sukkaFit false 2 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 5 = ["שלש", "כהלכתן", "ורביעית", "אפילו", "טפח"]) ∧
    (sukkaFit true 2 1 = false ∧ sukkaFit true 3 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoProperWallsAndAHandbreadth
