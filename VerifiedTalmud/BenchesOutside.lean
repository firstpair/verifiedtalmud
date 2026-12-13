import VerifiedTalmud.Catalog

namespace Talmud.BenchesOutside
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:1:33.
MODELING: Compare the eighty and three hundred bench reports at the assembly. For a hypothetical headcount suppose one seated scholar per bench. Neither report counts those beyond the railing. -/

def large (p : Person) (outside : Nat) (total : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ total=300+outside

def small (other : Nat) (total : Nat) := total=80+other

theorem commonAttendance (outside : Nat) (other : Nat) (total : Nat) : large «rebbi-yose-b-rebbu-abun» outside total → (small other total ↔ other=outside+220) := by
  unfold large small at *
  grind

theorem fixedOutsiders (outside : Nat) (total : Nat) : large «rebbi-yose-b-rebbu-abun» outside total → ¬small outside total := by
  unfold large small at *
  grind

end Talmud.BenchesOutside
