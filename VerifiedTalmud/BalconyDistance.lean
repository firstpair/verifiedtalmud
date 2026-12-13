import VerifiedTalmud.Catalog

namespace Talmud.BalconyDistance
open Catalog

/- SOURCE: Eruvin 84b:3–4.
MODELING: Use Abaye’s close-balcony argument where precisely one partition was made. Exclude outcomes for distances outside that argument. -/

def applies (p : Person) (gap : Nat) (upper lower : Prop) := p=abaye ∧ gap<10 ∧ ((upper ∧ ¬lower) ∨ (lower ∧ ¬upper))

theorem swap (n : Nat) (a b : Prop) : applies abaye n a b ↔ applies abaye n b a := by
  unfold applies at *
  grind

theorem edge (n : Nat) (a b : Prop) : applies abaye n a b ∧ ¬applies abaye (n+1) a b ↔ n=9 ∧ ¬(a ↔ b) := by
  unfold applies at *
  grind

end Talmud.BalconyDistance
