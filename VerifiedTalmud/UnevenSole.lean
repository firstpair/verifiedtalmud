import VerifiedTalmud.Catalog

namespace Talmud.UnevenSole
open Catalog

/- SOURCE: Shabbat 60b:18.
MODELING: Judah haNasi’s two ceilings on nail count. Fix the other sandal conditions. -/

def permit (p : Person) (count : Nat) (uneven : Prop) := p=rabi ∧ (count≤7 ∨ (uneven ∧ count≤13))

theorem exceptionBand (count : Nat) : permit rabi count True ∧ ¬permit rabi count False ↔ 8≤count ∧ count≤13 := by
  unfold permit at *
  grind

theorem lastInsertion (count : Nat) (uneven : Prop) : permit rabi count uneven → (¬permit rabi (count+1) uneven ↔ (uneven ∧ count=13) ∨ (¬uneven ∧ count=7)) := by
  unfold permit at *
  grind

end Talmud.UnevenSole
