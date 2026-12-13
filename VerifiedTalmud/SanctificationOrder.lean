import VerifiedTalmud.Catalog
/-! 31b:7–9. SOURCE compare the two interpretations of the timing around removal of sacred garments. The initial change from ordinary clothing is discussed separately. -/
namespace Talmud.SanctificationOrder
open Catalog

def order (t : Person) (remove dress first last : Nat) :=
  (if t = «rabbi-meir» then remove < first else first < remove) ∧
  remove < dress ∧ first < dress ∧ dress < last

theorem commonSequence (t : Person) (r d a b : Nat) (h : order t r d a b) :
    a < b ∧ r < b := by
  unfold order at h
  omega

theorem identifiable (t : Person) (r d a b : Nat) (h : order t r d a b) :
    t = «rabbi-meir» ↔ r < a := by
  unfold order at h
  split at h <;> grind

theorem tieImpossible (t : Person) (r d b : Nat) : ¬ order t r d r b := by
  simp [order]

end Talmud.SanctificationOrder
