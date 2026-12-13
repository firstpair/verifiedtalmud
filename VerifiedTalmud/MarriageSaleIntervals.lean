import VerifiedTalmud.Catalog

namespace Talmud.MarriageSaleIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Peah 6:2:6.
MODELING: Model the argument reported before Gamliel as transferring the invalidity conclusion from the new class to the earlier class. Use only the contrast across marriage without specifying whether acquisition or sale dates are decisive. -/

def transfer (p : Person) (prior : Prop) (later : Prop) (voidOld : Prop) (voidNew : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (prior ∧ later ∧ voidNew → voidOld)

def resistance (prior : Prop) (later : Prop) (voidOld : Prop) (voidNew : Prop) := prior ∧ later ∧ voidNew ∧ ¬voidOld

theorem whatTheAnalogyExcludes (prior : Prop) (later : Prop) (voidOld : Prop) (voidNew : Prop) : ¬transfer «rabbi-yehudah-b-ilai» prior later voidOld voidNew ↔ resistance prior later voidOld voidNew := by
  unfold transfer resistance at *
  grind

theorem onedirectionalPressure (prior : Prop) (later : Prop) : prior → later → transfer «rabbi-yehudah-b-ilai» prior later True False ∧ transfer «rabbi-yehudah-b-ilai» prior later False False := by
  unfold transfer at *
  grind

end Talmud.MarriageSaleIntervals
