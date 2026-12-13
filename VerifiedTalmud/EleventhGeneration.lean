import VerifiedTalmud.Catalog

namespace Talmud.EleventhGeneration
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:1:12.
MODELING: Restrict the debate to generation eleven. For a household record whether it contains any male or female applicants. Count an entire included group as eligible only when no member is excluded. -/

def broad (p : Person) (male : Prop) (female : Prop) := p=«shimon-bar-yochai» ∧ (male ∨ female)

def limited (p : Person) (male : Prop) (female : Prop) := p=«rabbi-elazar-b-shimon» ∧ female ∧ ¬male

theorem scopeDifference (male : Prop) (female : Prop) : broad «shimon-bar-yochai» male female ∧ ¬limited «rabbi-elazar-b-shimon» male female ↔ male := by
  unfold broad limited at *
  grind

theorem commonApproval (male : Prop) (female : Prop) : broad «shimon-bar-yochai» male female → (limited «rabbi-elazar-b-shimon» male female ↔ ¬male) := by
  unfold broad limited at *
  grind

end Talmud.EleventhGeneration
