import VerifiedTalmud.Catalog
/-! 28b:1. The flag says whether the eulogy is communal. Reading, learning, communal eulogy. -/
namespace Talmud.SynagogueConduct
open Catalog

def words : List String := ["ואין", "ניאותין", "בהם", "ואין", "מטיילין", "בהם", "ואין", "נכנסין", "בהן", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "ואין", "מספידין", "בהן", "הספד", "של", "יחיד", "אבל", "קורין", "בהן", "ושונין", "בהן", "ומספידין", "בהן", "הספד", "של", "רבים"]

abbrev publicEulogy3609 (communal : Bool) : Bool := communal

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואין", "ניאותין", "בהם", "ואין", "מטיילין", "בהם"]) ∧
    (publicEulogy3609 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 10 = ["אבל", "קורין", "בהן", "ושונין", "בהן", "ומספידין", "בהן", "הספד", "של", "רבים"]) ∧
    (publicEulogy3609 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SynagogueConduct
