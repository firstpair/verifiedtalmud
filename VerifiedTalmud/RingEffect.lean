import VerifiedTalmud.Catalog

namespace Talmud.RingEffect
open Catalog
set_option autoImplicit false

def ring (p : Person) (n : Nat) (a b : Prop) := p=«rebbi-abba-b-kahana» ∧ (n=48+7 ∧ ¬a ∧ b)

theorem quantity (n : Nat) (a b : Prop) (h : ring «rebbi-abba-b-kahana» n a b) : n=55 ∧ ¬(1<n → b → a) := by
  unfold ring at *
  grind

theorem criterion (n : Nat) (a b : Prop) (h : ring «rebbi-abba-b-kahana» n a b) (f : Nat → Prop) (k : f 1 ↔ b) (l : f n ↔ a) : ¬∀ i j : Nat, i≤j → f i → f j := by
  intro u
  have z := u 1 n
  unfold ring at h
  grind

end Talmud.RingEffect
