import VerifiedTalmud.Catalog

namespace Talmud.MistakenCommunity
open Catalog

/- SOURCE: Berakhot 27b:7–8.
MODELING: Compare a universalized reading of Rabbi’s answer with the suggested communal restriction. Redo means a required repetition. No individual ruling is inferred. -/

def general (p : Person) (erroneous : Prop) (redo : Prop) := p=rabi ∧ (erroneous → ¬redo)

def limited (p : Person) (community : Prop) (erroneous : Prop) (redo : Prop) := p=rabi ∧ (community → erroneous → ¬redo)

theorem distinguishingRuling (community : Prop) (erroneous : Prop) (redo : Prop) : limited rabi community erroneous redo ∧ ¬general rabi erroneous redo ↔ ¬community ∧ erroneous ∧ redo := by
  unfold general limited at *
  grind

theorem limitOfCommunalEvidence  : limited rabi True True False ∧ general rabi True False ∧ limited rabi False True True ∧ limited rabi False True False := by
  unfold general limited at *
  grind

end Talmud.MistakenCommunity
