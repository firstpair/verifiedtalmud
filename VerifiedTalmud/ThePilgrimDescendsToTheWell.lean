import VerifiedTalmud.Catalog
import VerifiedTalmud.BoardsForPilgrimsCattle
/-! 21a:1. The final two words of 20b:22 identify the human contrast in the discussion of Rabbi Yitzḥak bar Adda’s rule. The continuation describes going to the water to drink. Use the preceding model of eligibility for the boards. Assume ordinary access to the well and leave exceptional cases to the subsequent discussion. -/
namespace Talmud.ThePilgrimDescendsToTheWell
open Catalog

def words : List String := ["מטפס", "ועולה", "מטפס", "ויורד"]

abbrev boards1645 := Talmud.BoardsForPilgrimsCattle.boardsPermitted
abbrev prior1645 := Talmud.BoardsForPilgrimsCattle.words
def inPassage (p : Person) : Bool := [«rabbi-yitzhak-b-adda»].contains p

theorem textualCase  :
    (inPassage «rabbi-yitzhak-b-adda» = true ∧
     (words.drop 0).take 4 = ["מטפס", "ועולה", "מטפס", "ויורד"]) ∧
    (prior1645.drop 26 = ["אבל","אדם"] ∧ boards1645 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yitzhak-b-adda» = true ∧
     (words.drop 0).take 4 = ["מטפס", "ועולה", "מטפס", "ויורד"]) ∧
    (boards1645 p false ≠ boards1645 p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePilgrimDescendsToTheWell
