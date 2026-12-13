import VerifiedTalmud.Catalog
/-! 6:4:1. SOURCE authorization to receive at a specified place. MODELING only the period of continued permission, not validity of delivery. -/
namespace Talmud.MessagePlace
open Catalog

def continues (v : Option Person) (now arrival : Nat) := v ≠ some «rabbi-elazar-b-pedat» ∧ now < arrival

theorem earlier (n a : Nat) : continues none n a ∧ ¬ continues (some «rabbi-elazar-b-pedat») n a ↔ n < a := by
  simp [continues]

theorem coincide (a : Nat) :
    (∀ n, continues none n a ↔ continues (some «rabbi-elazar-b-pedat») n a) ↔ a = 0 := by
  constructor
  · intro h
    have e := h 0
    simp [continues] at e
    omega
  · rintro rfl
    simp [continues]

theorem delay (n a k : Nat) : continues none n (a+k) ∧ ¬ continues none n a ↔
    a ≤ n ∧ n < a+k := by
  simp [continues,and_comm]

end Talmud.MessagePlace
