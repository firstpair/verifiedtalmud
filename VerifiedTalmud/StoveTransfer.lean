import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 4:3:2. Abba citing Rav Judah distinguishes a collapsed recess from transfer between stoves. Jeremiah son of Simeon permits even moving to a hotter stove.
MODEL: Restrict to the described return of an already heated vessel and otherwise qualifying stoves. Compare a conjectural no-increase restriction with the report.
-/
namespace Talmud.StoveTransfer
open Catalog

def permits (v : Person) (stoveTransfer : Prop) (oldHeat newHeat : Nat) :=
  stoveTransfer ∧ (newHeat ≤ oldHeat ∨ v = «rebbi-jeremiah-b-rebbi-simeon»)

theorem rejectsCap (s : Prop) (a b : Nat) :
    (permits «rebbi-jeremiah-b-rebbi-simeon» s a b ∧ ¬ (s ∧ b ≤ a)) ↔
    s ∧ a < b := by
  simp [permits]
  grind

theorem noUniformBound (a : Nat) :
    ∃ b, permits «rebbi-jeremiah-b-rebbi-simeon» True a b ∧ ¬ b ≤ a := by
  exact ⟨a+1,by simp [permits]⟩

theorem independent (a b : Nat) :
    permits «rebbi-jeremiah-b-rebbi-simeon» True a b ∧
    ¬ permits «rebbi-jeremiah-b-rebbi-simeon» False a b := by
  simp [permits]

end Talmud.StoveTransfer
