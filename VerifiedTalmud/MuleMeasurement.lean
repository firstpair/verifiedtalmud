import VerifiedTalmud.Catalog

namespace Talmud.MuleMeasurement
open Catalog

/- SOURCE: Menachot 103b:19–20.
MODELING: Distinguish Joshua ben Levi's report of measurement from an inference of impurity. Universal applies the contrary purity testimony to this case. -/

def account (p : Person) (measured : Prop) := p=«rabbi-yehoshua-b-levi» ∧ measured

def testimony (impure : Prop) (universal : Prop) := universal → ¬impure

def inference (measured : Prop) (impure : Prop) := measured → impure

theorem conflictLocalized (measured : Prop) (impure : Prop) (universal : Prop) : account «rabbi-yehoshua-b-levi» measured → testimony impure universal → universal → ¬inference measured impure := by
  unfold account testimony inference at *
  grind

theorem necessaryLimitation (measured : Prop) (impure : Prop) (universal : Prop) : account «rabbi-yehoshua-b-levi» measured → inference measured impure → (testimony impure universal ↔ ¬universal) := by
  unfold account testimony inference at *
  grind

end Talmud.MuleMeasurement
