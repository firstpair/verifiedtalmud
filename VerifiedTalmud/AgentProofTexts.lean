import VerifiedTalmud.Catalog

namespace Talmud.AgentProofTexts
open Catalog
set_option autoImplicit false

def includesAgent (p : Person) (o t : Prop) := p=«rabbi-yishmael-b-elisha» ∧ o ∨ p=«hizkiyah-b-hiyya» ∧ t

theorem eitherWay (o t : Prop) : (¬includesAgent «rabbi-yishmael-b-elisha» o t ∧ ¬includesAgent «hizkiyah-b-hiyya» o t) ↔ ¬(o ∨ t) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «hizkiyah-b-hiyya» := by decide
  unfold includesAgent at *
  grind

theorem exceptional (o t : Prop) (a : includesAgent «rabbi-yishmael-b-elisha» o t ∨ includesAgent «hizkiyah-b-hiyya» o t) (outside : Prop) (e : ¬outside) : ¬((o ∨ t) → outside) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «hizkiyah-b-hiyya» := by decide
  unfold includesAgent at *
  grind

end Talmud.AgentProofTexts
