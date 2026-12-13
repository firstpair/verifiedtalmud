import VerifiedTalmud.Catalog

namespace Talmud.CampReferences
open Catalog

/- SOURCE: Sanhedrin 42b:15–16.
MODELING: Pappa interprets the repeated word camp at two nested levels starting from the Levite camp. Model ordinal occurrences only, setting the Levite level at an arbitrary index. -/

def campReferences (p : Person) (initial : Nat) (first : Nat) (second : Nat) := p=«rav-pappa» ∧ (first=initial+1 ∧ second=first+1)

theorem criterion (initial : Nat) (first : Nat) (second : Nat) (h : campReferences «rav-pappa» initial first second) : first≠second ∧ second=initial+2 := by
  unfold campReferences at *
  grind

theorem consequence (initial : Nat) (first : Nat) (second : Nat) (h : campReferences «rav-pappa» initial first second) : 2*first=initial+second := by
  unfold campReferences at *
  grind

end Talmud.CampReferences
