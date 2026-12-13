import VerifiedTalmud.Catalog

namespace Talmud.RennetSources
open Catalog

/- SOURCE: Chullin 116b:15–16.
MODELING: Compare Rabbi Yohanan's permission for stomach contents in two cases with the concluding exclusion of the carcass stomach lining. Restrict to these two materials. -/

def permission (p : Person) (carcass : Prop) (foreign : Prop) (contents : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (carcass ∨ foreign) ∧ contents

def excluded (carcass : Prop) (skin : Prop) := carcass ∧ skin

theorem materialBoundary (carcass : Prop) (foreign : Prop) (contents : Prop) (skin : Prop) : ¬(contents ∧ skin) → excluded carcass skin → ¬permission «rabbi-yochanan-b-napacha» carcass foreign contents := by
  unfold permission excluded at *
  grind

theorem carcassCase (carcass : Prop) (foreign : Prop) (contents : Prop) (skin : Prop) : carcass → ¬(contents ↔ skin) → (permission «rabbi-yochanan-b-napacha» carcass foreign contents ↔ ¬excluded carcass skin) := by
  unfold permission excluded at *
  grind

end Talmud.RennetSources
