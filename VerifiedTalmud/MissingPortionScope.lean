import VerifiedTalmud.Catalog

namespace Talmud.MissingPortionScope
open Catalog

/- SOURCE: Zevachim 110a:9–11.
MODELING: Compare the proposed broad reading of Abaye's report from Rav with the reply restricted to a shortage inside. Agreement means conceding exemption. No outside result is asserted. -/

def wide (p : Person) (inside : Prop) (outside : Prop) (agree : Prop) := p=abaye ∧ (inside ∨ outside → agree)

def limited (inside : Prop) (agree : Prop) := inside → agree

theorem whatWouldDistinguish (inside : Prop) (outside : Prop) (agree : Prop) : limited inside agree ∧ ¬wide abaye inside outside agree ↔ outside ∧ ¬inside ∧ ¬agree := by
  unfold wide limited at *
  grind

theorem whyTheInferenceStalls (inside : Prop) (outside : Prop) (agree : Prop) : outside → ¬inside → limited inside True ∧ limited inside False ∧ (wide abaye inside outside agree ↔ agree) := by
  unfold wide limited at *
  grind

end Talmud.MissingPortionScope
