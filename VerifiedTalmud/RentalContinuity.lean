import VerifiedTalmud.Catalog

namespace Talmud.RentalContinuity
open Catalog

/- SOURCE: Bava Metzia 98b:6–9.
MODELING: Abba bar Memel leaves successive transactions open. Compare continuation by full inclusion of liabilities with continuation by any overlap. No secure catalog identification. -/

def rentalContinuity (shared : Nat) (extra : Nat) := 0<shared ∧ 0<extra

theorem criterion (shared : Nat) (extra : Nat) : rentalContinuity shared extra ↔ 0<shared ∧ shared<shared+extra := by
  unfold rentalContinuity at *
  grind

theorem consequence (shared : Nat) (extra : Nat) : ¬rentalContinuity shared 0 ∧ (rentalContinuity 1 extra ↔ 0<extra) := by
  unfold rentalContinuity at *
  grind

/- SOURCE: Bava Metzia 98b:2–4.
MODELING: Ulla uses the primary oath about natural death to extend to the contested rental identification despite no matching admission. -/

def expandedOath (p : Person) (admitted : Prop) (primary : Prop) (extend : Prop) := p=«ulla» ∧ (admitted ∨ (primary ∧ extend))

theorem expandedOathCase (admitted : Prop) (primary : Prop) : expandedOath «ulla» admitted primary True ∧ ¬expandedOath «ulla» admitted primary False ↔ primary ∧ ¬admitted := by
  unfold expandedOath at *
  grind

theorem expandedOathResult (primary : Prop) (extend : Prop) : ¬expandedOath «ulla» False primary extend ↔ ¬primary ∨ ¬extend := by
  unfold expandedOath at *
  grind

end Talmud.RentalContinuity
