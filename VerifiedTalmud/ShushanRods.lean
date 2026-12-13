import VerifiedTalmud.Catalog

namespace Talmud.ShushanRods
open Catalog
set_option autoImplicit false

def medium (p : Person) (cubits hands : Nat) := p = «rabbi-yochanan-b-napacha» ∧ hands = 6*cubits
def table (p : Person) (n length width : Nat) := p = «rabbi-meir» ∧ length=12*n ∧ width=6*n

theorem recover (n a b : Nat) (t : table «rabbi-meir» n a b) :
    medium «rabbi-yochanan-b-napacha» (2*n) a ∧ medium «rabbi-yochanan-b-napacha» n b ∧ a=2*b := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-meir» := by decide
  unfold medium table at *
  grind

theorem unique (h : Nat) (dims : table «rabbi-meir» 1 (2*h) h) (n : Nat) :
    medium «rabbi-yochanan-b-napacha» n (n*h) := by
  have x : h=6 := by unfold table at dims; omega
  subst h
  exact ⟨rfl,Nat.mul_comm _ _⟩

end Talmud.ShushanRods
