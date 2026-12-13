import VerifiedTalmud.Catalog

namespace Talmud.SandalPrecedent
open Catalog

/- SOURCE: Yoma 78a:4.
MODELING: Keep the report of crossing apart from Rav Ashi’s prospective restriction. Allowed denotes initial leave only. -/

def rule (p : Person) (allowed : Prop) (sandal : Prop) := p=«rav-ashi» ∧ (sandal → ¬allowed)

theorem practiceGap (happened : Prop) (allowed : Prop) (sandal : Prop) : rule «rav-ashi» allowed sandal → sandal → happened → ¬(happened → allowed) := by
  unfold rule at *
  grind

theorem consistentReport (happened : Prop) : happened → rule «rav-ashi» False True ∧ ¬rule «rav-ashi» True True := by
  unfold rule at *
  grind

end Talmud.SandalPrecedent
