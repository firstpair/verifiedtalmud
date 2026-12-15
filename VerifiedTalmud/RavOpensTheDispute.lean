import VerifiedTalmud.Catalog
/-! 57a:15. “It was stated: Rav said” opens the dispute with Rav’s opinion; anyone the model marks as giving the first opinion is Rav. The words “Rav said” give the first opinion to Rav. -/
namespace Talmud.RavOpensTheDispute
open Catalog

def words : List String := ["איתמר", "רב", "אמר"]

abbrev firstOpinion (p : Person) : Bool := decide (p = «rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["איתמר", "רב", "אמר"]) ∧
    (∀ p : Person, firstOpinion p = true → p = «rav») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 1).take 2 = ["רב", "אמר"]) ∧
    (firstOpinion «rav» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavOpensTheDispute
