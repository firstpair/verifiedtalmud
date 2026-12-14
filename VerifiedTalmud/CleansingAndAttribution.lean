import VerifiedTalmud.Catalog

namespace Talmud.CleansingAndAttribution
open Catalog

/- SOURCE: Avodah Zarah 74b:7.
MODELING: Compare Rabbi’s cleansing permission against the prohibition for the stripped earthenware press if the cases overlap. Treat peeling and cleansing as independent conditions, not synonyms. Rava assigns the final prohibition to the Rabbis. -/

def permission (p : Person) (cleansed : Prop) (permitted : Prop) := p=rabi ∧ (cleansed → permitted)

def finalRule (p : Person) (peeled : Prop) (permitted : Prop) := p=rava ∧ (peeled → ¬permitted)

theorem exactOverlap (cleansed : Prop) (peeled : Prop) : (∃ verdict : Prop, permission rabi cleansed verdict ∧ finalRule rava peeled verdict) ↔ ¬cleansed ∨ ¬peeled := by
  unfold permission finalRule
  constructor
  · grind
  · intro h
    refine ⟨cleansed, ?_⟩
    grind

theorem distinctVerdicts (cleansed : Prop) (peeled : Prop) (permitted : Prop) : cleansed → peeled → ∀ b : Prop, permission rabi cleansed permitted ∧ finalRule rava peeled b ↔ permitted ∧ ¬b := by
  unfold permission finalRule at *
  grind

end Talmud.CleansingAndAttribution
