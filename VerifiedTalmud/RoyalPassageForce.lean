import VerifiedTalmud.Catalog

namespace Talmud.RoyalPassageForce
open Catalog

/- SOURCE: Sanhedrin 20b:7.
MODELING: Model the force of this passage under Rabbi Yose and Rabbi Yehuda. On the warning-only interpretation any actual permission for a listed act would need an independent source. Do not equate that interpretation with an absolute prohibition. -/

def grant (p : Person) (stated : Prop) (permitted : Prop) := p=«rabbi-yose-b-chalafta» ∧ (stated → permitted)

def warning (p : Person) (stated : Prop) (permitted : Prop) (otherBasis : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (stated ∧ permitted → otherBasis)

theorem simultaneousRequirements (stated : Prop) (permitted : Prop) (otherBasis : Prop) : stated → (grant «rabbi-yose-b-chalafta» stated permitted ∧ warning «rabbi-yehudah-b-ilai» stated permitted otherBasis ↔ permitted ∧ otherBasis) := by
  unfold grant warning at *
  grind

theorem noFurtherSource (stated : Prop) (permitted : Prop) (otherBasis : Prop) : stated → ¬otherBasis → (grant «rabbi-yose-b-chalafta» stated permitted ↔ ¬warning «rabbi-yehudah-b-ilai» stated permitted otherBasis) := by
  unfold grant warning at *
  grind

end Talmud.RoyalPassageForce
