import VerifiedTalmud.Catalog

namespace Talmud.SamuelVow
open Catalog

/- SOURCE: Jerusalem Nazir 9:6:1. Nehorai's analogy, Yose's
alternative and the reply from Samuel's expressed fear of Saul.
MODELING: A shared word does not itself force shared legal status.
Test the transfer premise separately. The exclusivity of the two
interpretations is not presumed. -/

def transfer (via : Person) (sameSense : Prop) (status : Person → Prop) :=
  via = «rabbi-nehorai» ∧ status «samson» ∧ (sameSense → status «samuel-(prophet)»)

def fearReading (via : Person) (fear : Person → Person → Prop) :=
  via = «rabbi-yose-b-chalafta» ∧ ∀ human, ¬ fear «samuel-(prophet)» human

def reply (via : Person) (fear : Person → Person → Prop) :=
  via = «rabbi-nehorai» ∧ fear «samuel-(prophet)» «king-saul»

theorem counterexample (f : Person → Person → Prop) (h : reply «rabbi-nehorai» f) :
    ¬ fearReading «rabbi-yose-b-chalafta» f ∧ f «samuel-(prophet)» «king-saul» := by
  exact ⟨fun y => y.2 _ h.2,h.2⟩

theorem necessaryBridge (same : Prop) :
    (∀ s, transfer «rabbi-nehorai» same s → s «samuel-(prophet)») ↔ same := by
  constructor
  · intro h
    have k := h (fun x => x = «samson» ∨ same) ⟨rfl,.inl rfl,fun a => .inr a⟩
    simpa [«samson»,«samuel-(prophet)»] using k
  · exact fun hs _ t => t.2.2 hs

theorem byAlternatives (s : Person → Prop) (f : Person → Person → Prop) (same : Prop)
    (a : transfer «rabbi-nehorai» same s) (h : reply «rabbi-nehorai» f)
    (only : same ∨ fearReading «rabbi-yose-b-chalafta» f) : s «samuel-(prophet)» := by
  exact a.2.2 (only.resolve_right (counterexample f h).1)

theorem replyInsufficient (f : Person → Person → Prop) (h : reply «rabbi-nehorai» f) :
    ¬ fearReading «rabbi-yose-b-chalafta» f ∧
    ∃ s, transfer «rabbi-nehorai» False s ∧ s «samson» ∧ ¬ s «samuel-(prophet)» := by
  exact ⟨(counterexample f h).1, fun x => x = «samson», ⟨rfl,rfl,False.elim⟩,
    rfl, by decide⟩

end Talmud.SamuelVow
