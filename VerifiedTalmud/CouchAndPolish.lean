import VerifiedTalmud.Catalog

namespace Talmud.CouchAndPolish
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:23.
MODELING: Jeremiah's classification by weaving is challenged by the frame being polished. Formalize the reply by allowing the perforated Caesarean construction as the exception. Do not claim that all such couches have holes. -/

def bed (p : Person) (onFrame : Prop) := p=«rabbi-yirmeyah» ∧ onFrame

def objection (onFrame : Prop) (polished : Prop) := onFrame → ¬polished

def answer (onFrame : Prop) (polished : Prop) (holes : Prop) := onFrame → ¬polished ∨ holes

theorem onlyException (onFrame : Prop) (polished : Prop) (holes : Prop) : answer onFrame polished holes ∧ ¬objection onFrame polished ↔ bed «rabbi-yirmeyah» onFrame ∧ polished ∧ holes := by
  unfold bed objection answer at *
  grind

theorem evidenceAgainstTheClassification (onFrame : Prop) (polished : Prop) (holes : Prop) : polished → ¬holes → (answer onFrame polished holes ↔ ¬bed «rabbi-yirmeyah» onFrame) := by
  unfold bed answer at *
  grind

end Talmud.CouchAndPolish
