import VerifiedTalmud.Catalog

namespace Talmud.FirstStudyError
open Catalog

/- SOURCE: Pesachim 112a:13.
MODELING: Akiva’s counsel and the explanation given with alternate attributions. Assume a corrected text prevents this particular textual error, not all learning errors. -/

def advice (p : Person) (newTopic : Prop) (corrected : Prop) := p=Person.akiva ∧ (newTopic → corrected)

def prevention (corrected : Prop) (earlyError : Prop) := corrected → ¬earlyError

def risk (earlyError : Prop) (persistent : Prop) := earlyError → persistent

theorem preventionScope (newTopic : Prop) (corrected : Prop) (earlyError : Prop) (persistent : Prop) : advice Person.akiva newTopic corrected → prevention corrected earlyError → newTopic → ¬(earlyError ∧ persistent) := by
  unfold advice prevention at *
  grind

theorem observedError (newTopic : Prop) (corrected : Prop) (earlyError : Prop) (persistent : Prop) : newTopic → earlyError → risk earlyError persistent → persistent ∧ (¬advice Person.akiva newTopic corrected ∨ ¬prevention corrected earlyError) := by
  unfold advice prevention risk at *
  grind

end Talmud.FirstStudyError
