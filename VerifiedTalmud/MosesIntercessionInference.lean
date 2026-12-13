import VerifiedTalmud.Catalog

namespace Talmud.MosesIntercessionInference
open Catalog

/- SOURCE: Berakhot 32a:14.
MODELING: Separate the interpreted request to desist, Moses' inference of possible influence and renewed prayer from the earlier inability to speak. The last implication is an explicit feasibility assumption. -/

def reading (p : Person) (request : Prop) (depends : Prop) := p=«rabbi-elazar-b-pedat» ∧ (request → depends)

def response (p : Person) (depends : Prop) (prays : Prop) := p=«moses» ∧ (depends → prays)

def speech (prays : Prop) (canSpeak : Prop) := prays → canSpeak

theorem requiredChange (request : Prop) (depends : Prop) (prays : Prop) (canSpeak : Prop) : reading «rabbi-elazar-b-pedat» request depends → response «moses» depends prays → speech prays canSpeak → request → canSpeak ∧ depends := by
  unfold reading response speech at *
  grind

theorem limitOfReversal  : reading «rabbi-elazar-b-pedat» False True ∧ response «moses» True True ∧ speech True True := by
  unfold reading response speech at *
  grind

end Talmud.MosesIntercessionInference
