import VerifiedTalmud.Catalog

namespace Talmud.EarlyVegetables
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:4:1.
MODELING: Rabbi permits immediately after the sabbatical year. The initial opinion waits for an early comparable crop. Count endDate as the first day of the new year. -/

def immediate (p : Person) (date : Nat) (endDate : Nat) := p=rabi ∧ endDate≤date

def ordinary (date : Nat) (early : Nat) := early≤date

theorem waitingGap (date : Nat) (endDate : Nat) (early : Nat) : immediate rabi date endDate ∧ ¬ordinary date early ↔ endDate≤date ∧ date<early := by
  unfold immediate ordinary at *
  grind

theorem convergence (endDate : Nat) (early : Nat) : (∀ d, immediate rabi d endDate ↔ ordinary d early) ↔ endDate=early := by
  unfold immediate ordinary
  constructor
  · intro h; have a := h endDate; have b := h early; grind
  · grind

end Talmud.EarlyVegetables
