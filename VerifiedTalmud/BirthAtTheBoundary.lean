import VerifiedTalmud.Catalog

namespace Talmud.BirthAtTheBoundary
open Catalog

/- SOURCE: Bava Batra 123b:1.
MODELING: Model Hama bar Hanina's explanation of Yocheved's birth between the walls. Use a single journey with entry inclusive and no subsequent departure. -/

def journey (p : Person) (conception : Nat) (entry : Nat) (birth : Nat) := p=«yokheved» ∧ conception<entry ∧ entry≤birth

theorem latestEntry (conception : Nat) (entry : Nat) (birth : Nat) (shift : Nat) : journey «yokheved» conception entry birth → (journey «yokheved» conception (entry+shift) birth ↔ shift≤birth-entry) := by
  unfold journey at *
  grind

theorem uniqueBoundary (conception : Nat) (entry : Nat) (birth : Nat) : journey «yokheved» conception entry birth → (birth=conception+1 → entry=birth) ∧ (conception+1<birth → journey «yokheved» conception (conception+1) birth ∧ journey «yokheved» conception birth birth) := by
  unfold journey at *
  grind

end Talmud.BirthAtTheBoundary
