import VerifiedTalmud.Catalog

namespace Talmud.PropertyEvasion
open Catalog

/- SOURCE: Ketubot 79a:6–8.
MODELING: Zeira distinguishes transfers of everything from partial transfers with no protective clause. Work with a positive gift within the estate. -/

def propertyEvasion (p : Person) (gift : Nat) (estate : Nat) (clause : Prop) := p=«rav-zera» ∧ (gift=estate ∨ clause)

theorem criterion (gift : Nat) (estate : Nat) (h : gift≤estate) : propertyEvasion «rav-zera» gift estate True ∧ ¬propertyEvasion «rav-zera» gift estate False ↔ gift<estate := by
  unfold propertyEvasion at *
  grind

theorem consequence (gift : Nat) (estate : Nat) (clause : Prop) (h : propertyEvasion «rav-zera» gift estate clause) : ¬propertyEvasion «rav-zera» gift (estate+1) clause ↔ ¬clause := by
  unfold propertyEvasion at *
  grind

end Talmud.PropertyEvasion
