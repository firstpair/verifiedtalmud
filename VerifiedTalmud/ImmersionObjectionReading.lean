import VerifiedTalmud.Catalog

namespace Talmud.ImmersionObjectionReading
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:1:10.
MODELING: Compare the earlier-day lapse explanation with Rav Huna's broader event class. Restrict the comparison to the two suggested triggers and a pending immersion. No practical guidance. -/

def narrow (p : Person) (previous : Prop) (forgot : Prop) (needed : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (needed → previous ∧ forgot)

def wide (p : Person) (previous : Prop) (forgot : Prop) (dream : Prop) (needed : Prop) := p=«rav-huna» ∧ (needed → previous ∧ forgot ∨ dream)

theorem whyTheExampleMatters (previous : Prop) (forgot : Prop) (dream : Prop) (needed : Prop) : wide «rav-huna» previous forgot dream needed ∧ ¬narrow «rabbi-yehoshua-b-levi» previous forgot needed ↔ needed ∧ dream ∧ (¬previous ∨ ¬forgot) := by
  unfold narrow wide at *
  grind

theorem forgottenPremise (previous : Prop) (forgot : Prop) (dream : Prop) (needed : Prop) : ¬forgot → needed → ¬narrow «rabbi-yehoshua-b-levi» previous forgot needed ∧ (wide «rav-huna» previous forgot dream needed ↔ dream) := by
  unfold narrow wide at *
  grind

end Talmud.ImmersionObjectionReading
