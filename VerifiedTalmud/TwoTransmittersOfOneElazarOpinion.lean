import VerifiedTalmud.Catalog
/-! 26b:1. The edition supplies the question of advance writing. The first account permits and the second forbids it, both in the name of the mishnaic Rabbi Elazar. Two tannaim transmit different interpretations of the same authority. Their names are not specified here. -/
namespace Talmud.TwoTransmittersOfOneElazarOpinion
open Catalog

def words : List String := ["קשיא", "דר'", "אלעזר", "אדר'", "אלעזר", "תרי", "תנאי", "ואליבא", "דר\"א"]

abbrev accounts : List (Person × Bool) := [(«rabbi-elazar-b-shamua»,true),(«rabbi-elazar-b-shamua»,false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 1).take 2 = ["דר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 5 = ["קשיא", "דר'", "אלעזר", "אדר'", "אלעזר"]) ∧
    (accounts.map Prod.snd = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 5).take 4 = ["תרי", "תנאי", "ואליבא", "דר\"א"]) ∧
    (accounts.length = 2 ∧ accounts.map Prod.fst = [«rabbi-elazar-b-shamua»,«rabbi-elazar-b-shamua»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTransmittersOfOneElazarOpinion
