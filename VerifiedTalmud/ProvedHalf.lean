import VerifiedTalmud.Catalog

namespace Talmud.ProvedHalf
open Catalog
set_option autoImplicit false

def oath (p : Person) (n : Nat) (s : Prop) := n=100-50 ∧ (p=«rabbi-chiyya» ∧ s ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬s)

theorem remainder (n : Nat) (s : Prop) (x : oath «rabbi-chiyya» n s ∨ oath «rabbi-yochanan-b-napacha» n s) : n=50 ∧ (s ↔ oath «rabbi-chiyya» n s) := by
  have distinct : «rabbi-chiyya» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold oath at *
  grind

theorem offset (n m : Nat) (s t : Prop) (x : oath «rabbi-chiyya» n s) (y : oath «rabbi-yochanan-b-napacha» m t) : n=m ∧ n+m=100 ∧ ¬(s ↔ t) := by
  have distinct : «rabbi-chiyya» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold oath at *
  grind

end Talmud.ProvedHalf
