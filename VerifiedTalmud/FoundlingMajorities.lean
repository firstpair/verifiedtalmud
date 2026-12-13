import VerifiedTalmud.Catalog

namespace Talmud.FoundlingMajorities
open Catalog

/- SOURCE: Ketubot 15b:7–8.
MODELING: Pappa’s two applications of majority among two groups. Model only the two majority grounds, without deciding the tied case. -/

def food (p : Person) (jewish : Nat) (other : Nat) := p=«rav-pappa» ∧ 2*other>jewish+other

def property (p : Person) (jewish : Nat) (other : Nat) := p=«rav-pappa» ∧ 2*jewish>jewish+other

theorem tieGap (jewish : Nat) (other : Nat) : ¬food «rav-pappa» jewish other ∧ ¬property «rav-pappa» jewish other ↔ jewish=other := by
  unfold food property at *
  grind

theorem sharpTransition (jewish : Nat) (other : Nat) : food «rav-pappa» jewish other → ¬property «rav-pappa» (jewish+1) other := by
  unfold food property at *
  grind

end Talmud.FoundlingMajorities
