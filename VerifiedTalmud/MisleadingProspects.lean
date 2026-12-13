import VerifiedTalmud.Catalog

namespace Talmud.MisleadingProspects
open Catalog

/- SOURCE: Bava Metzia 58b:10.
MODELING: Take Rabbi Yehuda's addition together with the grain referral case. Limit the test to those two acts and their stated circumstances. -/

def warning (p : Person) (directs : Prop) (knows : Prop) (looks : Prop) (funds : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((directs ∧ knows) ∨ (looks ∧ ¬funds))

theorem hiddenConditions (directs : Prop) (knows : Prop) (looks : Prop) (funds : Prop) : directs → looks → (¬warning «rabbi-yehudah-b-ilai» directs knows looks funds ↔ funds ∧ ¬knows) := by
  unfold warning at *
  grind

theorem independentConcern (directs : Prop) (knows : Prop) (looks : Prop) (funds : Prop) : funds → (warning «rabbi-yehudah-b-ilai» directs knows looks funds ↔ directs ∧ knows) := by
  unfold warning at *
  grind

end Talmud.MisleadingProspects
