import VerifiedTalmud.Catalog

namespace Talmud.OneRowInterruptions
open Catalog

/- SOURCE: Jerusalem Talmud Peah 6:3:6.
MODELING: Test the canal criterion against treating every intervening night as a break. Combine the two stated examples only under the assumption that neither introduces another interruption. -/

def plough (lift : Prop) := ¬lift

def stricter (lift : Prop) (overnight : Prop) := ¬lift ∧ ¬overnight

theorem separatingCase (lift : Prop) (overnight : Prop) : plough lift ∧ ¬stricter lift overnight ↔ overnight ∧ ¬lift := by
  unfold plough stricter at *
  grind

theorem timeVersusContinuity (overnight : Prop) : ∀ test : Prop → Prop, ¬((test overnight ↔ plough True) ∧ (test overnight ↔ plough False)) := by
  unfold plough at *
  grind

end Talmud.OneRowInterruptions
