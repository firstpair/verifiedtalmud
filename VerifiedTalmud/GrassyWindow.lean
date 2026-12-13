import VerifiedTalmud.Catalog

namespace Talmud.GrassyWindow
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:1:1–2.
MODELING: With height and location satisfied, count lattice against horizontal width, excluding grass per Yose ben Abun. Take nonoverlapping widths. -/

def sabbath (p : Person) (width : Nat) (lattice : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ 4+lattice≤width

def mistake (width : Nat) (lattice : Nat) (grass : Nat) := 4+lattice+grass≤width

theorem accountingError (width : Nat) (lattice : Nat) (grass : Nat) : sabbath «rebbi-yose-b-rebbu-abun» width lattice → (¬mistake width lattice grass ↔ width-(4+lattice)<grass) := by
  unfold sabbath mistake at *
  grind

theorem borderline (width : Nat) (lattice : Nat) (grass : Nat) : width=4+lattice → (sabbath «rebbi-yose-b-rebbu-abun» width lattice ∧ ¬mistake width lattice grass ↔ grass>0) := by
  unfold sabbath mistake at *
  grind

end Talmud.GrassyWindow
