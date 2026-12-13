import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryBread
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:2:3.
MODELING: Contrast ordinary wheat or barley usage with Yose’s local case embracing five grains. OtherGrain denotes one of the other three alone. No botanical inference from the biblical word for produce. -/

def standard (wheat : Prop) (barley : Prop) := wheat ∨ barley

def regional (wheat : Prop) (barley : Prop) (otherGrain : Prop) (varied : Prop) := wheat ∨ barley ∨ (varied ∧ otherGrain)

theorem additionalBreads (wheat : Prop) (barley : Prop) (otherGrain : Prop) (varied : Prop) : regional wheat barley otherGrain varied ∧ ¬standard wheat barley ↔ varied ∧ otherGrain ∧ ¬wheat ∧ ¬barley := by
  unfold standard regional at *
  grind

theorem uninformativeExamples (wheat : Prop) (barley : Prop) (otherGrain : Prop) : wheat ∨ barley → regional wheat barley otherGrain False ∧ regional wheat barley otherGrain True := by
  unfold regional at *
  grind

end Talmud.OrdinaryBread
