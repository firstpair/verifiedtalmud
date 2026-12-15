import VerifiedTalmud.Catalog
/-! 79b:14. The challenge itself begins on Sanhedrin 80a. Use 80a:1 as context. His example requires a group of humans that can include an innocent person. The first reading excludes the innocent and the second concerns oxen. -/
namespace Talmud.RavasChallengeFromAbbaHalafta
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev speaker := «rava»
abbrev compatible (human includesInnocent : Bool) := human && includesInnocent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (speaker = «rava» ∧ words.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (compatible true false = false ∧ compatible false true = false ∧ compatible true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasChallengeFromAbbaHalafta
