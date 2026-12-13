import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:2:10. Resh Lakish restricts transmission to the person's other hand. Johanan extends it to another person's hand.
MODEL: individual qualifying contacts with a distinct hand for sancta, excluding the disputed loaf and any further chain.
-/
namespace Talmud.HandTransfer
open Catalog

def reaches (v : Person) (owner target : Person) :=
  (v = «rabbi-shimon-b-lakish» ∧ owner=target) ∨ v = «rabbi-yochanan-b-napacha»

theorem batch {α : Type} (owner target : α → Person) :
    (∀ i, reaches «rabbi-shimon-b-lakish» (owner i) (target i) ↔
      reaches «rabbi-yochanan-b-napacha» (owner i) (target i)) ↔
      ¬ ∃ i, owner i ≠ target i := by
  simp [reaches,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]

theorem commonOwner (a b : Person) :
    (∃ x, reaches «rabbi-shimon-b-lakish» x a ∧ reaches «rabbi-shimon-b-lakish» x b) ↔
      a=b := by
  simp [reaches,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]

theorem anonymization (map : Person → Person) :
    (∀ a b, reaches «rabbi-shimon-b-lakish» (map a) (map b) →
      reaches «rabbi-shimon-b-lakish» a b) ↔ (∀ a b, map a = map b → a=b) := by
  simp [reaches,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]

end Talmud.HandTransfer
