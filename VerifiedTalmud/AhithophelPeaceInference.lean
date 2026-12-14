import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 11a:19. Ahithophel extends the concession for domestic peace to peace for the whole world.
MODEL: Assume the relevant stakes are ordered and permission is upward closed, with the household case permitted. This articulates the extra premise of the a fortiori argument.
-/
namespace Talmud.AhithophelPeaceInference
open Catalog

def test (v : Person) (p : Nat → Prop) (h : Nat) := v=«achitofel» ∧ p h ∧ ∀ a b, a≤b → p a → p b

theorem criterion (p : Nat → Prop) (h x : Nat) (q : test «achitofel» p h) (k : ¬p x) :
    x<h := by
  apply Nat.lt_of_not_ge
  intro f
  exact k (q.2.2 h x f q.2.1)

theorem boundary (p : Nat → Prop) (h x : Nat) (q : test «achitofel» p h) (k : h≤x) :
    test «achitofel» p x := by
  exact ⟨rfl,q.2.2 h x k q.2.1,q.2.2⟩

end Talmud.AhithophelPeaceInference
