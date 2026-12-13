import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 19a:13-14. Rav Ashi’s unresolved alternatives for pebbles propelled by a kick give quarter or half damages.
MODEL: Use units of one quarter of the base currency to avoid rounding. Neither reading is selected.
-/
namespace Talmud.PebbleAwardInverse
open Catalog

def test (v : Person) (damage award : Nat) := v=«rav-ashi» ∧ (award=damage ∨ award=2*damage)

theorem identify (d a b : Nat) (x : test «rav-ashi» d a) (y : test «rav-ashi» d b) (k : a<b) :
    a=d ∧ b=2*a ∧ b-a=d := by
  simp [test] at * <;> omega

theorem overlap (d e : Nat) (h : d<e) :
    (∃ a, test «rav-ashi» d a ∧ test «rav-ashi» e a) ↔ e=2*d := by
  constructor
  · rintro ⟨a,x,y⟩; simp [test] at *; omega
  · intro k; exact ⟨e,by simp [test,k]⟩

end Talmud.PebbleAwardInverse
