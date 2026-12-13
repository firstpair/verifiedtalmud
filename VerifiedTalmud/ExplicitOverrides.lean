import VerifiedTalmud.Catalog

namespace Talmud.ExplicitOverrides
open Catalog

/- SOURCE: Eruvin 46b:13–14.
MODELING: Compare the proposed default favoring Rabbi Yehuda against Rabbi Shimon with Rav's explicit contrary decision in this dispute. Assume exclusive outcomes. -/

def defaultRule (express : Prop) (judah : Prop) := ¬express → judah

def decision (p : Person) (express : Prop) (shimon : Prop) := p=rav ∧ (express → shimon)

theorem specificDisplacement (express : Prop) (judah : Prop) (shimon : Prop) : decision rav express shimon → express → ¬(judah ∧ shimon) → defaultRule express judah ∧ ¬judah := by
  unfold defaultRule decision at *
  grind

theorem reconstructingTheSource (express : Prop) (judah : Prop) (shimon : Prop) : decision rav express shimon → defaultRule express judah → ¬(judah ↔ shimon) → (shimon ↔ express) := by
  unfold defaultRule decision at *
  grind

end Talmud.ExplicitOverrides
