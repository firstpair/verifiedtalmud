import VerifiedTalmud.Catalog

namespace Talmud.OpinionChange
open Catalog
set_option autoImplicit false

def stages (p : Person) (a b c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ a<c ∧ c≤b

theorem chronology (a b c : Nat) (x : stages «rabbi-yochanan-b-napacha» a b c) : a<b ∧ ¬stages «rabbi-yochanan-b-napacha» b a c := by
  unfold stages at *
  grind

theorem delay (a b c k : Nat) (h : stages «rabbi-yochanan-b-napacha» a b c) : stages «rabbi-yochanan-b-napacha» a b (c+k) ↔ k≤b-c := by
  unfold stages at *
  grind

end Talmud.OpinionChange
