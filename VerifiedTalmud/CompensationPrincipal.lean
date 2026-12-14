import VerifiedTalmud.Catalog

namespace Talmud.CompensationPrincipal
open Catalog

/- SOURCE: Bava Kamma 86a:8.
MODELING: Compare cash principal only. Rava earmarks the whole for land for the worker and assigns its produce separately. -/

def split (p : Person) (major : Nat) (minor : Nat) (worker : Nat) (master : Nat) := p=abaye ∧ worker=major ∧ master=minor

def fund (p : Person) (major : Nat) (minor : Nat) (worker : Nat) (master : Nat) := p=rava ∧ worker=major+minor ∧ master=0

theorem totalPreserved (major : Nat) (minor : Nat) (worker : Nat) (master : Nat) : split abaye major minor worker master ∨ fund rava major minor worker master → worker+master=major+minor := by
  unfold split fund at *
  grind

theorem compatibility (major : Nat) (minor : Nat) (worker : Nat) (master : Nat) : split abaye major minor worker master → (fund rava major minor worker master ↔ minor=0) := by
  unfold split fund at *
  grind

end Talmud.CompensationPrincipal
