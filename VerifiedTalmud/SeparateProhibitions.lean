import VerifiedTalmud.Catalog

namespace Talmud.SeparateProhibitions
open Catalog

/- SOURCE: Keritot 3a:3.
MODELING: Rabbi Elazar reports Rabbi Hoshaya's division for the two oil prohibitions under one shared sanction. Count each distinct violated prohibition once. -/

def oil (p : Person) (preparation : Nat) (useCount : Nat) (offerings : Nat) := p=«rabbi-elazar-b-pedat» ∧ preparation≤1 ∧ useCount≤1 ∧ offerings=preparation+useCount

theorem doubleLiability (preparation : Nat) (useCount : Nat) (offerings : Nat) : oil «rabbi-elazar-b-pedat» preparation useCount offerings → (1<offerings ↔ preparation=1 ∧ useCount=1) := by
  unfold oil at *
  grind

theorem singleOffering (preparation : Nat) (useCount : Nat) (offerings : Nat) : oil «rabbi-elazar-b-pedat» preparation useCount offerings → (offerings=1 ↔ preparation≠useCount) := by
  unfold oil at *
  grind

end Talmud.SeparateProhibitions
