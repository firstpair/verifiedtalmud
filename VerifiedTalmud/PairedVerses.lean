import VerifiedTalmud.Catalog

namespace Talmud.PairedVerses
open Catalog

/- SOURCE: Megillah 31a:12–13.
MODELING: Within a chosen set of passages in each division, count references to might and count those references paired with humility once each. Yohanan’s general claim is an assumption distinct from the three examples. -/

def pairs (p : Person) (torah : Nat) (prophets : Nat) (writings : Nat) (matched : Nat) := p=«rabbi-yochanan-b-napacha» ∧ matched=torah+prophets+writings

def examples (torah : Nat) (prophets : Nat) (writings : Nat) := 0<torah ∧ 0<prophets ∧ 0<writings

theorem threefoldMinimum (torah : Nat) (prophets : Nat) (writings : Nat) (matched : Nat) : pairs «rabbi-yochanan-b-napacha» torah prophets writings matched → examples torah prophets writings → 3≤matched ∧ (matched=3 → torah=1 ∧ prophets=1 ∧ writings=1) := by
  unfold pairs examples at *
  grind

theorem limitsOfExamples (torah : Nat) (prophets : Nat) (writings : Nat) : examples torah prophets writings → (1<torah ∨ 1<prophets ∨ 1<writings) → ¬pairs «rabbi-yochanan-b-napacha» torah prophets writings 3 := by
  unfold pairs examples at *
  grind

end Talmud.PairedVerses
