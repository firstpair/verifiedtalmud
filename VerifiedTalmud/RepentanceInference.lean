import VerifiedTalmud.Catalog

namespace Talmud.RepentanceInference
open Catalog

/- SOURCE: Gittin 57b:5.
MODELING: Nebuzaradan's internal a fortiori reasoning presupposes at least monotonic accountability with greater numbers. Compare it with strict increase without assigning quantitative punishment. -/

def weak (p : Person) (count : Nat) (one : Nat) (many : Nat) := p=«nebuzaradan» ∧ 1<count ∧ one≤many

def strong (p : Person) (count : Nat) (one : Nat) (many : Nat) := p=«nebuzaradan» ∧ 1<count ∧ one<many

theorem nonzeroConsequence (count : Nat) (one : Nat) (many : Nat) : weak «nebuzaradan» count one many → 0<one → 0<many := by
  unfold weak at *
  grind

theorem limitOfTheComparison (count : Nat) (one : Nat) (many : Nat) : weak «nebuzaradan» count one many → (¬strong «nebuzaradan» count one many ↔ one=many) := by
  unfold weak strong at *
  grind

end Talmud.RepentanceInference
