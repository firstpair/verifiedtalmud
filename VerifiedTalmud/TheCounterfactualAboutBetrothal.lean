import VerifiedTalmud.Catalog
/-! 111a:1. The question on 110b supposes an unforeseen outcome that would have changed the decision to marry. The first flag means the outcome was foreseen. The Gemara invokes Reish Lakish’s saying to assume acceptance even with advance knowledge in this case. The proof is conditional on that assumption. -/
namespace Talmud.TheCounterfactualAboutBetrothal
open Catalog

def words : List String := ["דמינח", "ניחא", "לה", "בכל", "דהו", "כריש", "לקיש", "דאמר", "ר\"ל", "טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו:"]

abbrev objection309 (foreseen stillAccepts : Bool) := !foreseen && !stillAccepts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["כריש", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["דמינח", "ניחא", "לה", "בכל", "דהו", "כריש", "לקיש"]) ∧
    (objection309 false a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 6 = ["טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו:"]) ∧
    (objection309 f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheCounterfactualAboutBetrothal
