import VerifiedTalmud.Catalog

namespace Talmud.RetroactiveWitness
open Catalog

/- SOURCE: Bava Kamma 73a:4–7.
MODELING: The challenge to Abaye concerns later testimony between initial false testimony and exposure. Test only that hypothesized sequence. Do not adopt it as the final interpretation. -/

def disputed (p : Person) (first : Nat) (later : Nat) (exposure : Nat) := p=abaye ∧ (first<later ∧ later<exposure)

theorem criterion (first : Nat) (later : Nat) (exposure : Nat) (h : disputed abaye first later exposure) : first+2≤exposure := by
  unfold disputed at *
  grind

theorem consequence (first : Nat) (later : Nat) (exposure : Nat) (h : exposure=first+2) : disputed abaye first later exposure ↔ later=first+1 := by
  unfold disputed at *
  grind

end Talmud.RetroactiveWitness
