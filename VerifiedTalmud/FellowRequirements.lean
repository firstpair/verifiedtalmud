import VerifiedTalmud.Catalog
/-! 2:3:1. DISPUTE the proposed additions to admission as a fellow. MODELING the four extra conditions as positive tests for compliance. -/
namespace Talmud.FellowRequirements
open Catalog

def qualifies (v : Option Person) (base flock restraint purity study : Prop) :=
  base ∧ (v = some «rabbi-yehudah-b-ilai» → flock ∧ restraint ∧ purity ∧ study)

theorem refinement (b f r p s : Prop) : qualifies (some «rabbi-yehudah-b-ilai») b f r p s → qualifies none b f r p s := by
  simp [qualifies]
  grind

theorem distinction (b f r p s : Prop) :
    qualifies none b f r p s ∧ ¬ qualifies (some «rabbi-yehudah-b-ilai») b f r p s ↔
    b ∧ (¬ f ∨ ¬ r ∨ ¬ p ∨ ¬ s) := by
  simp [qualifies]
  grind

theorem separate : qualifies none True True True True False ∧
    ¬ qualifies (some «rabbi-yehudah-b-ilai») True True True True False := by simp [qualifies]

end Talmud.FellowRequirements
