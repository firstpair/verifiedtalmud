import VerifiedTalmud.Catalog
/-! 146b:15. The section ends as Rav Huna begins a statement; anyone the model marks as the speaker is Rav Huna. The words “Rav Huna said” name him as the speaker. -/
namespace Talmud.RavHunaOpensAStatement
open Catalog

def words : List String := ["אמר", "רב", "הונא"]

abbrev speaker (p : Person) : Bool := decide (p = «rav-huna»)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (∀ p : Person, speaker p = true → p = «rav-huna») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (speaker «rav-huna» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavHunaOpensAStatement
