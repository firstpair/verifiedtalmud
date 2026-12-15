import VerifiedTalmud.Catalog
/-! 113b:1. Priority. The aligned explanation supplies the maternal uncle and the competing sons and daughters. With a daughter alone she inherits in this comparison. No. Among just these two classes, when daughters are present they inherit exactly in the absence of sons. -/
namespace Talmud.SheshetOnMaternalUnclePriority
open Catalog

def words : List String := ["למאי", "הלכתא", "אמר", "רב", "ששת", "לקדם"]

abbrev daughterInherits (sons daughters : Nat) := decide (sons = 0 ∧ 0 < daughters)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 4 = ["אמר", "רב", "ששת", "לקדם"]) ∧
    (daughterInherits 0 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s d : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 1 = ["לקדם"]) ∧
    (0 < d → (daughterInherits s d = true ↔ s = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [daughterInherits]; omega

end Talmud.SheshetOnMaternalUnclePriority
