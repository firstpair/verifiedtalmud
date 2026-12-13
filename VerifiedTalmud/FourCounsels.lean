import VerifiedTalmud.Catalog

namespace Talmud.FourCounsels
open Catalog

/- SOURCE: Pesachim 112b:3–6.
MODELING: Rabbi's four counsels include one with three reported interpretations. Count the other three once each. Distinguish rival readings of one counsel from independent instructions. -/

def counsels (p : Person) (shared : Nat) (readings : Nat) := p=rabi ∧ shared+1=4 ∧ readings=3

def flatten (shared : Nat) (readings : Nat) (count : Nat) := count=shared+readings

theorem overcount (shared : Nat) (readings : Nat) (count : Nat) : counsels rabi shared readings → flatten shared readings count → count=6 ∧ count-4=2 := by
  unfold counsels flatten at *
  grind

theorem restoringTheCount (shared : Nat) (readings : Nat) (count : Nat) : counsels rabi shared readings → (shared+count=4 ↔ count=1) := by
  unfold counsels at *
  grind

end Talmud.FourCounsels
