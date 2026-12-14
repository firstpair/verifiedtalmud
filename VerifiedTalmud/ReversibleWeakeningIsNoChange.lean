import VerifiedTalmud.Catalog
/-! 94a:15. Weakening of an animal that can be restored by fattening. The first flag says the animal was weakened, the second that the loss is reversible. Only to reversible weakening; an irreversible change remains a change, and without weakening the question does not arise. -/
namespace Talmud.ReversibleWeakeningIsNoChange
open Catalog

def words : List String := ["ועד", "כאן", "לא", "קאמר", "ר\"ש", "בן", "אלעזר", "התם", "אלא", "בהכחשה", "דהדר"]

abbrev noChange (weakened reversible : Bool) : Bool := weakened && reversible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 4 = ["קאמר", "ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 8).take 3 = ["אלא", "בהכחשה", "דהדר"]) ∧
    (noChange true true = true ∧ noChange w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 8 = ["ועד", "כאן", "לא", "קאמר", "ר\"ש", "בן", "אלעזר", "התם"]) ∧
    (noChange false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReversibleWeakeningIsNoChange
