import VerifiedTalmud.Catalog

namespace Talmud.EldestReturn
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:5:1.
MODELING: If the eldest declines, approach all other brothers. Return to him only after universal refusal. Count each other brother once. -/

def eldestReturn (others : Nat) (refused : Nat) (eldestRefused : Prop) := eldestRefused ∧ refused=others

theorem criterion (others : Nat) (refused : Nat) (eldestRefused : Prop) : ¬eldestReturn others refused eldestRefused ∧ eldestReturn others (refused+1) eldestRefused ↔ eldestRefused ∧ refused+1=others := by
  unfold eldestReturn at *
  grind

theorem consequence (others : Nat) (refused : Nat) (eldestRefused : Prop) (h : eldestReturn others refused eldestRefused) : ¬eldestReturn (others+1) refused eldestRefused ∧ eldestReturn (others+1) (refused+1) eldestRefused := by
  unfold eldestReturn at *
  grind

end Talmud.EldestReturn
