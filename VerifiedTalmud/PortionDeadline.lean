import VerifiedTalmud.Catalog

namespace Talmud.PortionDeadline
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:3:1.
MODELING: Compare cancellation for an already registered participant before the first endpoint or, for Simeon, the later endpoint. Do not extend the later cutoff to new registration. Independently measure capacity in whole olive volumes. -/

def cancel (p : Option Person) (early late now : Nat) :=
  now<early ∨ (p=some «shimon-bar-yochai» ∧ now<late)

theorem interval (a b t : Nat) :
    (cancel (some «shimon-bar-yochai») a b t ∧ ¬cancel none a b t) ↔ a≤t ∧ t<b := by
  simp [cancel]
  omega

theorem window (a b : Nat) :
    (∃ t, cancel (some «shimon-bar-yochai») a b t ∧ ¬cancel none a b t) ↔ a<b := by
  simp only [interval]
  constructor
  · rintro ⟨t,h,k⟩
    omega
  · intro h
    exact ⟨a,by omega⟩

theorem capacity (q n more : Nat) (h : n≤q) :
    n+more≤q ↔ more≤q-n := by
  omega

end Talmud.PortionDeadline
