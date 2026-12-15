import VerifiedTalmud.Catalog
/-! 93b:14. The reporting verb ends this side and the ruling opens Eruvin 94a. Use 94a:1 as context. With distances l and r from each origin to the old boundary, an equal travel distance must fit both sides. -/
namespace Talmud.ShmuelsOpeningAndTheFormerPartition
open Catalog

def words : List String := ["ושמואל", "אמר"]

abbrev speaker := «shmuel-(amora)»
abbrev withinFormerSide (distance boundary : Nat) := distance ≤ boundary

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["ושמואל", "אמר"]) ∧
    (speaker = «shmuel-(amora)» ∧ words.drop 1 = ["אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d l r : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["ושמואל", "אמר"]) ∧
    ((withinFormerSide d l ∧ withinFormerSide d r) ↔ d ≤ min l r) := by
  refine ⟨by decide, ?_⟩
  unfold withinFormerSide
  omega

end Talmud.ShmuelsOpeningAndTheFormerPartition
