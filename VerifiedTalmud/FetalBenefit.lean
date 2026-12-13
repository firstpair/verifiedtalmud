import VerifiedTalmud.Catalog

namespace Talmud.FetalBenefit
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:1:7.
MODELING: Test the competing explanations for final acquisition. Abstract loss of the first claim through either recognized fetal rights or abandonment. A sufficiency model for the objection only. -/

def explained (transfer : Prop) (abandoned : Prop) (last : Prop) := (last ↔ transfer ∨ abandoned)

def affirm (p : Person) (transfer : Prop) := p=«shmuel-(amora)» ∧ transfer

def deny (p : Person) (transfer : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬transfer

theorem counterexampleToProof (abandoned : Prop) : abandoned → explained True abandoned True ∧ explained False abandoned True ∧ affirm «shmuel-(amora)» True ∧ deny «rabbi-elazar-b-pedat» False := by
  unfold explained affirm deny at *
  grind

theorem discriminatingPremise (transfer : Prop) (abandoned : Prop) (last : Prop) : explained transfer abandoned last → ¬abandoned → last → affirm «shmuel-(amora)» transfer ∧ ¬deny «rabbi-elazar-b-pedat» transfer := by
  unfold explained affirm deny at *
  grind

end Talmud.FetalBenefit
