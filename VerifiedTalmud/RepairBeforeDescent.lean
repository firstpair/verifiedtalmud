import VerifiedTalmud.Catalog

namespace Talmud.RepairBeforeDescent
open Catalog

/- SOURCE: Shabbat 118b:14.
MODELING: Use the son's account of Rabbah's practice. Assume repair after the break and completed before descent in discrete time. -/

def practice (p : Person) (breakTime : Nat) (repair : Nat) (descent : Nat) := p=«rabbah-b-nachmani» ∧ breakTime<repair ∧ repair<descent

theorem minimumInterval (breakTime : Nat) (repair : Nat) (descent : Nat) : practice «rabbah-b-nachmani» breakTime repair descent → breakTime+2≤descent := by
  unfold practice at *
  grind

theorem slack (breakTime : Nat) (repair : Nat) (descent : Nat) : practice «rabbah-b-nachmani» breakTime repair descent → ∀ d : Nat, practice «rabbah-b-nachmani» breakTime (repair+d) descent ↔ d<descent-repair := by
  unfold practice at *
  grind

end Talmud.RepairBeforeDescent
