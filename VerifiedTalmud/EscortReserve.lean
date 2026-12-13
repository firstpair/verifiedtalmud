import VerifiedTalmud.Catalog

namespace Talmud.EscortReserve
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:3:4.
MODELING: Count the husband as one companion when present and zero otherwise. Generalize Hiyya bar Yosef's aim of retaining two companions during a temporary absence. -/

def reserve (p : Person) (students : Nat) (husband : Nat) (absent : Nat) := p=«rav-hiyya-b-yosef» ∧ students+husband≥absent+2

theorem minimumStudentCount (students : Nat) : (reserve «rav-hiyya-b-yosef» students 0 1 ↔ 3≤students) ∧ (reserve «rav-hiyya-b-yosef» students 1 1 ↔ 2≤students) := by
  unfold reserve at *
  grind

theorem limitOfTheTwoAccounts (absent : Nat) : (reserve «rav-hiyya-b-yosef» 3 0 absent ↔ absent≤1) ∧ (reserve «rav-hiyya-b-yosef» 2 1 absent ↔ absent≤1) := by
  unfold reserve at *
  grind

end Talmud.EscortReserve
