import VerifiedTalmud.Catalog

namespace Talmud.CategoryPermit
open Catalog
set_option autoImplicit false

/- The flags encode a normally permitted category and an instance
   serving the admitted food purpose. Compare exemption arguments only. -/
def reason (p : Person) (category food : Prop) :=
  category ∧ (p = «rabbi-yochanan-b-napacha» ∨ (p = «rabbi-shimon-b-lakish» ∧ food))

theorem gap (c f : Prop) :
    (reason «rabbi-yochanan-b-napacha» c f ∧ ¬reason «rabbi-shimon-b-lakish» c f) ↔
    c ∧ ¬f := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reason
  grind

theorem analogy_limit :
    reason «rabbi-yochanan-b-napacha» True False ∧
    ¬reason «rabbi-yochanan-b-napacha» False False ∧
    ¬reason «rabbi-shimon-b-lakish» True False := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reason,h]

theorem lost_information :
    ¬∃ rule : Prop → Prop, ∀ c f, rule c ↔ reason «rabbi-shimon-b-lakish» c f := by
  rintro ⟨r,h⟩
  have hn : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  have a := h True False
  have b := h True True
  simp [reason,hn] at a b
  contradiction

end Talmud.CategoryPermit
