import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 109b:1-2. Rava separates the oath to the convert from confession after the convert’s death.
MODEL: Use distinct event slots. Compare possible placements for death between oath and admission, not every case of restitution.
-/
namespace Talmud.LaterConfession
open Catalog

def test (v : Person) (oath death admits : Nat) := v=«rava» ∧ oath<death ∧ death<admits

theorem room (o a : Nat) :
    (∃ d, test «rava» o d a) ↔ o+2≤a := by
  constructor
  · rintro ⟨d,h⟩; simp [test] at h; omega
  · intro h; exact ⟨o+1,by simp [test]; omega⟩

theorem unique (o d : Nat) :
    test «rava» o d (o+2) ↔ d=o+1 := by
  simp [test] at * <;> omega

end Talmud.LaterConfession
