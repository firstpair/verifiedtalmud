import VerifiedTalmud.Catalog
/-! 66a:12. Any amount at all. On Abaye’s view, any positive amount forbids the mixture. -/
namespace Talmud.AbayeAnyAmount
open Catalog

def words : List String := ["אביי", "אמר", "במשהו"]

abbrev forbidsMixture (amount : Nat) : Bool := amount > 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 2 = ["אמר", "במשהו"]) ∧
    (forbidsMixture 1 = true ∧ forbidsMixture 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["אביי", "אמר"]) ∧
    (n > 0 → forbidsMixture n = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [forbidsMixture]
  omega

end Talmud.AbayeAnyAmount
