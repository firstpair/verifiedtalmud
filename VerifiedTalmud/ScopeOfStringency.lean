import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfStringency
open Catalog

/- SOURCE: Niddah 66a:20–21.
MODELING: Reconstruct Rava's distinction between a prohibition and a local stringency. Use the stated obligation when either ground applies. The model concerns the two textual rationales only. -/

def eitherGround (p : Person) (law : Prop) (custom : Prop) (required : Prop) := p=rava ∧ (required ↔ law ∨ custom)

theorem findingTheLegalGround (law : Prop) (custom : Prop) (required : Prop) : eitherGround rava law custom required → ¬custom → (required ↔ law) := by
  unfold eitherGround at *
  grind

theorem practiceCannotDecide (custom : Prop) (required : Prop) : required → (eitherGround rava True custom required ∧ eitherGround rava False custom required ↔ custom) := by
  unfold eitherGround at *
  grind

end Talmud.ScopeOfStringency
