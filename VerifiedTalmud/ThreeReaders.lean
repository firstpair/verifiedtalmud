import VerifiedTalmud.Catalog

namespace Talmud.ThreeReaders
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:1:12.
MODELING: Zeira’s comparison contrasts collective blessings at the boundaries with paired blessings by each reader. -/

def options (p : Person) (first : Nat) (middle : Nat) (last : Nat) (total : Nat) := p=«rav-zera» ∧ total=first+middle+last ∧ ((first=1 ∧ middle=0 ∧ last=1) ∨ (first=2 ∧ middle=2 ∧ last=2))

theorem identifyingObservation (first : Nat) (middle : Nat) (last : Nat) (total : Nat) : options «rav-zera» first middle last total → (middle=0 ↔ total=2) := by
  unfold options at *
  grind

theorem fourExtra (first : Nat) (middle : Nat) (last : Nat) (total : Nat) : options «rav-zera» first middle last total → (middle>0 ↔ total=2+4) := by
  unfold options at *
  grind

end Talmud.ThreeReaders
