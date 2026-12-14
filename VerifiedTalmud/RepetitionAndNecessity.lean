import VerifiedTalmud.Catalog

namespace Talmud.RepetitionAndNecessity
open Catalog

/- SOURCE: Zevachim 40a:9.
MODELING: Analyze Abaye's response by comparing repeated but dispensable clauses with a proposed additional indication for the four applications. -/

def counter (p : Person) (repeated : Prop) (required : Prop) := p=abaye ∧ repeated ∧ ¬required

def rule (repeated : Prop) (required : Prop) := repeated → required

def qualified (repeated : Prop) (required : Prop) (additional : Prop) := repeated ∧ additional → required

theorem repetitionAlone (repeated : Prop) (required : Prop) : counter abaye repeated required → ¬rule repeated required := by
  unfold counter rule at *
  grind

theorem scopeOfExtraSupport (repeated : Prop) (required : Prop) (additional : Prop) : counter abaye repeated required → (qualified repeated required additional ↔ ¬additional) := by
  unfold counter qualified at *
  grind

end Talmud.RepetitionAndNecessity
