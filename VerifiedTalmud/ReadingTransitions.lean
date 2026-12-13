import VerifiedTalmud.Catalog

namespace Talmud.ReadingTransitions
open Catalog

/- SOURCE: Yoma 69b:20.
MODELING: Abaye’s proposed topic distinction. Label readings by topic and isolate this test from time constraints. -/

def permitted (p : Person) (a : Nat) (b : Nat) := p=abaye ∧ a=b

theorem composeSkips (a : Nat) (b : Nat) (c : Nat) : permitted abaye a b → permitted abaye b c → permitted abaye a c := by
  unfold permitted at *
  grind

theorem locateChange (a : Nat) (b : Nat) (c : Nat) : ¬permitted abaye a c → permitted abaye a b → ¬permitted abaye b c := by
  unfold permitted at *
  grind

end Talmud.ReadingTransitions
