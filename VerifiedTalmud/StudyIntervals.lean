import VerifiedTalmud.Catalog

namespace Talmud.StudyIntervals
open Catalog
set_option autoImplicit false

def jubilee (p : Person) (base : Nat) :=
  if p = «rabbi-yose-b-chalafta» then base + 49 else base + 50

theorem recover (n : Nat) : jubilee «rabbi-yose-b-chalafta» n = 103 ↔ n = 54 := by
  simp [jubilee]

theorem sevenCycles (n : Nat) :
    jubilee «rabbi-yose-b-chalafta» n = n + 7 + 6 * 7 ∧ jubilee «rabbi-yose-b-chalafta» n + 1 = n + 50 := by
  simp [jubilee]

end Talmud.StudyIntervals
