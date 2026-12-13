import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 83a:15-16. Ben Zoma derives night followed by day from Creation in contrast with the sacrificial sequence.
MODEL: Index consecutive half-days from a night at zero. Compare the adopted pairing and the rejected day-first pairing on the same nonnegative indices.
-/
namespace Talmud.CreationDayPairing
open Catalog

def test (v : Person) (c : Prop) (x y : Nat) := v=«shimon-b-zoma» ∧ ((c ∧ x/2=y/2) ∨ (¬c ∧ (x+1)/2=(y+1)/2))

theorem criterion (x : Nat) :
    (test «shimon-b-zoma» True x (x+1) ↔ x%2=0) ∧ (test «shimon-b-zoma» False x (x+1) ↔ x%2=1) := by
  simp [test] at * <;> omega

theorem boundary (x y : Nat) :
    test «shimon-b-zoma» True x y ∧ test «shimon-b-zoma» False x y ↔ x=y := by
  simp [test] at * <;> omega

end Talmud.CreationDayPairing
