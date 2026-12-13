import VerifiedTalmud.Catalog
import VerifiedTalmud.Beitzah
/-! 5:8:1–2. Compare advance designation with a gift received from outside the boundary. Use the earlier straight-road coordinates and count distance from receipt in cubits. No transfer of the host restriction to the second case. -/
namespace Talmud.TruffleGift
open Catalog

open Beitzah
def gift (p : Person) (r : Nat) (guest receipt x : Int) :=
  p = «gamliel-the-twin» ∧ within r guest x ∧ within 4 receipt x

theorem extraRestriction (r : Nat) (g h a x : Int) :
    (takeHome true r g h x ∧ ¬ gift «gamliel-the-twin» r g a x) ↔
    within r g x ∧ (x < a - 4 ∨ a + 4 < x) := by
  simp [takeHome,gift,within]
  omega

theorem allDestinations (r : Nat) (g h a : Int) :
    (∀ x, takeHome true r g h x → gift «gamliel-the-twin» r g a x) ↔
    a-4 ≤ g-r ∧ g+r ≤ a+4 := by
  simp only [takeHome, gift, within, ite_true]
  constructor
  · intro f
    have l := f (g-r)
    have u := f (g+r)
    omega
  · intro e x k
    exact ⟨trivial, k.1, by omega⟩

theorem sharp (g h : Int) (r : Nat) :
    (∀ x, takeHome true r g h x → gift «gamliel-the-twin» r g g x) ↔ r ≤ 4 := by
  rw [allDestinations]
  omega

end Talmud.TruffleGift
