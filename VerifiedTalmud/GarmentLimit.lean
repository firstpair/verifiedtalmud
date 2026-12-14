import VerifiedTalmud.Catalog

namespace Talmud.GarmentLimit
open Catalog

/- SOURCE: Sanhedrin 60a:20.
MODELING: Test Hiyya's reductio hypothetically with one independent tear per occurrence, finite capacity and no replacement. The passage does not measure capacity. -/

def concern (p : Person) (heard : Nat) (capacity : Nat) := p=«rabbi-chiyya» ∧ capacity≤heard

def unqualified (tears : Nat) (heard : Nat) := tears=heard

theorem exhaustion (tears : Nat) (heard : Nat) (capacity : Nat) : concern «rabbi-chiyya» heard capacity → unqualified tears heard → ¬(tears<capacity) := by
  unfold concern unqualified at *
  grind

theorem reliefNeeded (tears : Nat) (heard : Nat) (capacity : Nat) : concern «rabbi-chiyya» heard capacity → tears<capacity → heard-capacity<heard-tears := by
  unfold concern at *
  grind

end Talmud.GarmentLimit
