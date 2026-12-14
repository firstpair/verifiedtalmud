import VerifiedTalmud.Catalog

namespace Talmud.DerivedLiquids
open Catalog

/- SOURCE: Chullin 112b:5–6.
MODELING: Compare a flesh-only screen to Rava's extension to the named derived substances. Preserve the Hebrew and English citation discrepancy without relying on verse numbering. -/

def baseRule (flesh : Prop) (sourceForbidden : Prop) := sourceForbidden ∧ flesh

def wider (p : Person) (flesh : Prop) (liquid : Prop) (sourceForbidden : Prop) := p=rava ∧ sourceForbidden ∧ (flesh ∨ liquid)

theorem addedGround (flesh : Prop) (liquid : Prop) (sourceForbidden : Prop) : wider rava flesh liquid sourceForbidden ∧ ¬baseRule flesh sourceForbidden ↔ sourceForbidden ∧ liquid ∧ ¬flesh := by
  unfold baseRule wider at *
  grind

theorem relevanceOfOrigin (flesh : Prop) (liquid : Prop) : ¬(wider rava flesh liquid True ↔ wider rava flesh liquid False) ↔ flesh ∨ liquid := by
  unfold wider at *
  grind

end Talmud.DerivedLiquids
