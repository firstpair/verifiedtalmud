import VerifiedTalmud.Catalog

namespace Talmud.SuspectSeller
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:2:3.
MODELING: Compare Ammi’s extension to a known suspect with the restriction to uncertainty. Hebrew names the respondent Yose, English Assi. No identity assigned to the respondent. -/

def proposal (p : Person) (suspect : Prop) (allowed : Prop) := p=«rabbi-ammi» ∧ (suspect → allowed)

def reply (known : Prop) (suspect : Prop) (allowed : Prop) := (¬known → allowed) ∧ (known ∧ suspect → ¬allowed)

theorem irreconcilableCase (known : Prop) (suspect : Prop) (allowed : Prop) : known → suspect → ¬(proposal «rabbi-ammi» suspect allowed ∧ reply known suspect allowed) := by
  unfold proposal reply at *
  grind

theorem uncertainSeller (known : Prop) (suspect : Prop) (allowed : Prop) : ¬known → (proposal «rabbi-ammi» suspect allowed ∧ reply known suspect allowed ↔ allowed) := by
  unfold proposal reply at *
  grind

end Talmud.SuspectSeller
