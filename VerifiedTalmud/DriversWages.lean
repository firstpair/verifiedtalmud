import VerifiedTalmud.Catalog

namespace Talmud.DriversWages
open Catalog

/- SOURCE: Avodah Zarah 62b:2.
MODELING: Rava contrasts modest wages and higher driver fees under the Sabbatical produce penalty. A variable cutoff models that contrast, without proposing a textual rate. -/

def driversWages (p : Person) (small : Nat) (driver : Nat) (cutoff : Nat) := p=rava ∧ (small<cutoff ∧ cutoff≤driver)

theorem criterion (small : Nat) (driver : Nat) (cutoff : Nat) (h : driversWages rava small driver cutoff) : small<driver := by
  unfold driversWages at *
  grind

theorem consequence (small : Nat) (driver : Nat) (cutoff : Nat) (h : driver=small+1) : driversWages rava small driver cutoff ↔ cutoff=driver := by
  unfold driversWages at *
  grind

end Talmud.DriversWages
