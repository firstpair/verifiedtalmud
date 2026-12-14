import VerifiedTalmud.Catalog

namespace Talmud.FirstbornClock
open Catalog

/- SOURCE: Rosh Hashanah 6b:17–18.
MODELING: Compare Abaye’s birth clock and Aha bar Yaakov’s eligibility clock. The reconciliation applies the clocks to distinct cases. Use the same year length solely to compare offsets. -/

def birth (p : Person) (born : Nat) (year : Nat) (now : Nat) := p=abaye ∧ born+year≤now

def fitness (p : Person) (eligible : Nat) (year : Nat) (now : Nat) := p=«rav-aha-b-yaakov» ∧ eligible+year≤now

theorem earlierClock (born : Nat) (eligible : Nat) (year : Nat) (now : Nat) : born≤eligible → fitness «rav-aha-b-yaakov» eligible year now → birth abaye born year now := by
  unfold birth fitness at *
  grind

theorem distinctMaturities (born : Nat) (eligible : Nat) (year : Nat) : (∃ n : Nat, birth abaye born year n ∧ ¬fitness «rav-aha-b-yaakov» eligible year n) ↔ born<eligible := by
  unfold birth fitness
  constructor
  · rintro ⟨n,h,k⟩; grind
  · intro h; exact ⟨born+year,by grind⟩

end Talmud.FirstbornClock
