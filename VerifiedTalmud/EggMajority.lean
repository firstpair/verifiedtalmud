import VerifiedTalmud.Catalog

namespace Talmud.EggMajority
open Catalog

/- SOURCE: Bekhorot 8a:6–8.
MODELING: Use Yohanan’s majority rule for emergence and return on the eve. Model whole units of volume, without deciding between explanations of an empty inspection. -/

def qualifies (p : Person) (part total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ part≤total ∧ total<2*part

theorem complement (a n : Nat) (h : a≤n) : qualifies «rabbi-yochanan-b-napacha» a n ↔ n-a<a := by
  unfold qualifies at *
  grind

theorem edge (a n : Nat) (h : a<n) : ¬qualifies «rabbi-yochanan-b-napacha» a n ∧ qualifies «rabbi-yochanan-b-napacha» (a+1) n ↔ a=n/2 := by
  unfold qualifies at *
  grind

end Talmud.EggMajority
