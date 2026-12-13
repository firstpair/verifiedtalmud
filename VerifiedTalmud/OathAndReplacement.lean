import VerifiedTalmud.Catalog

namespace Talmud.OathAndReplacement
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:3:4.
MODELING: Use the before-and-after example and the report from Jacob bar Aha. Represent payment of sound leaven by its full value and suppose the old stock would instead be cheaper. -/

def account (p : Person) (oath : Nat) (start : Nat) (finish : Nat) (payment : Nat) (good : Nat) (paid : Nat) := p=«rabbi-yaakov-b-acha» ∧ oath<start ∧ start≤finish ∧ finish<payment ∧ paid=good

theorem unavoidableInterval (oath : Nat) (start : Nat) (finish : Nat) (payment : Nat) (good : Nat) (paid : Nat) : account «rabbi-yaakov-b-acha» oath start finish payment good paid → finish-start+2≤payment-oath := by
  unfold account at *
  grind

theorem depreciationCannotReduceTheAward (oath : Nat) (start : Nat) (finish : Nat) (payment : Nat) (good : Nat) (depreciated : Nat) (paid : Nat) : account «rabbi-yaakov-b-acha» oath start finish payment good paid → depreciated<good → depreciated<paid ∧ paid-depreciated=good-depreciated := by
  unfold account at *
  grind

end Talmud.OathAndReplacement
