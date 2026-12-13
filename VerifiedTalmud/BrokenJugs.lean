import VerifiedTalmud.Catalog

namespace Talmud.BrokenJugs
open Catalog
set_option autoImplicit false

def admissions (p : Person) (l h s : Nat) := p=«rabbi-yudan» ∧ (l≤h ∧ s=l+l)

theorem deficit (l h s : Nat) (x : admissions «rabbi-yudan» l h s) : l+h-s=h-l ∧ s≤l+h := by
  unfold admissions at *
  grind

theorem full (l h s : Nat) (x : admissions «rabbi-yudan» l h s) : s=l+h ↔ l=h := by
  unfold admissions at *
  grind

end Talmud.BrokenJugs
