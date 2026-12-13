import VerifiedTalmud.Catalog

namespace Talmud.DowryRepurchase
open Catalog

/- SOURCE: Yevamot 67a:2–3.
MODELING: In Rav Yehuda’s two-item case, assume equal present values and scale the stated numbers in thousand-dinar units. Distinguish collection on the contract from payment for the second item. -/

def account (p : Person) (credit price outlay : Nat) :=
 p=«rav-yehudah-b-yechezkel» ∧ 0<credit ∧ 2*price=2*credit ∧ credit+outlay=2*price

theorem extra (c v k : Nat) (h : account «rav-yehudah-b-yechezkel» c v k) : k=c ∧ v=c := by
  unfold account at *
  grind

theorem gap (c v k : Nat) (h : account «rav-yehudah-b-yechezkel» c v k) : v≤c ∧ c<2*v := by
  unfold account at *
  grind

end Talmud.DowryRepurchase
