import VerifiedTalmud.Catalog

namespace Talmud.AltarLedgeCondition
open Catalog

/- SOURCE: Zevachim 62a:10.
MODELING: Test listed structural requirements, treating a salt patch as cosmetic and not as a restored horn. Rabbi Yose ben Yehuda adds the projecting ledge. No claim of sufficiency for the entire service. -/

def common (horn : Prop) (ramp : Prop) (base : Prop) (square : Prop) := horn ∧ ramp ∧ base ∧ square

def extra (p : Person) (horn : Prop) (ramp : Prop) (base : Prop) (square : Prop) (ledge : Prop) := p=«rabbi-yose-b-yehudah» ∧ horn ∧ ramp ∧ base ∧ square ∧ ledge

def appearance (horn : Prop) (patched : Prop) := horn ∨ patched

theorem separateRequirement (horn : Prop) (ramp : Prop) (base : Prop) (square : Prop) (ledge : Prop) : ¬(common horn ramp base square ↔ extra «rabbi-yose-b-yehudah» horn ramp base square ledge) ↔ common horn ramp base square ∧ ¬ledge := by
  unfold common extra at *
  grind

theorem cosmeticCounterexample (horn : Prop) (ramp : Prop) (base : Prop) (square : Prop) (ledge : Prop) (patched : Prop) : ¬horn → patched → ledge → appearance horn patched ∧ ¬common horn ramp base square ∧ ¬extra «rabbi-yose-b-yehudah» horn ramp base square ledge := by
  unfold common extra appearance at *
  grind

end Talmud.AltarLedgeCondition
