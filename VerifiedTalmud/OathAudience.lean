import VerifiedTalmud.Catalog

namespace Talmud.OathAudience
open Catalog
set_option autoImplicit false

/- The narrow syntactic reading and the objection about prior notice.
   The two recipients are distinguished only as in the exchange. -/
def response (p : Person) (divine published explained : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ ¬divine ∧ (published → explained)

theorem required_notice (d e : Prop) :
    response «rabbi-yochanan-b-napacha» d True e ↔ ¬d ∧ e := by
  simp [response]

theorem two_readings (d p e : Prop) :
    response «rabbi-yochanan-b-napacha» d p e ∧ ¬(¬d ∧ ¬p) ↔
      ¬d ∧ p ∧ e := by
  unfold response
  grind

theorem independent (e : Prop) :
    (∀ p, response «rabbi-yochanan-b-napacha» False p e) ↔ e := by
  constructor
  · exact fun h => (h True).2.2 trivial
  · exact fun h _ => ⟨rfl,id,fun _ => h⟩

end Talmud.OathAudience
