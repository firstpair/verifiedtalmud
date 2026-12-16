import VerifiedTalmud.Catalog
/-! 32b:22. Abaye’s example on 33a is an Egyptian myrtle. Four of seven leaves fall and three remain at each base. A strict majority must fall and at least three must remain. -/
namespace Talmud.SevenLeavesAtEachBase
open Catalog

def words : List String := ["אמר", "אביי", "משכחת", "לה"]

abbrev survives206 (lost : Nat) := 7 < 2 * lost ∧ 3 ≤ 7 - lost

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "משכחת", "לה"]) ∧
    (survives206 4 ∧ 7 - 4 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "משכחת", "לה"]) ∧
    (survives206 n ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold survives206
  omega

end Talmud.SevenLeavesAtEachBase
