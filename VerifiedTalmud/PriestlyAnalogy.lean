import VerifiedTalmud.Catalog

namespace Talmud.PriestlyAnalogy
open Catalog
set_option autoImplicit false

/- Candidate positions differ about subsequent return, while each
   requires a bill of divorce. A policy selecting either may vary by case. -/
def alternatives (strict : Person) (divorce returnLater : Bool → Prop) :=
  strict = «rabbi-meir» ∧ divorce true ∧ ¬returnLater true ∧ divorce false

theorem no_selection (d r : Bool → Prop) (a : alternatives «rabbi-meir» d r)
    (choice : Nat → Bool) : ¬∃ n, ¬d (choice n) := by
  rintro ⟨n,h⟩
  cases e : choice n
  · exact h (e.symm ▸ a.2.2.2)
  · exact h (e.symm ▸ a.2.1)

theorem priest (d r : Bool → Prop) (a : alternatives «rabbi-meir» d r)
    (constraint : ∀ b, d b → ¬r b) : ∀ b, ¬r b := by
  intro b
  cases b
  · exact constraint false a.2.2.2
  · exact a.2.2.1

theorem new_premise (d r : Bool → Prop) (a : alternatives «rabbi-meir» d r)
    (extra : Prop) : ((∃ b, ¬d b) ∨ ¬extra) ↔ ¬extra := by
  constructor
  · rintro (⟨b,h⟩ | he)
    · exact False.elim (no_selection d r a (fun _ => b) ⟨0,h⟩)
    · exact he
  · exact Or.inr

end Talmud.PriestlyAnalogy
