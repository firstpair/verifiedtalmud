import VerifiedTalmud.Catalog

namespace Talmud.WellAttribution
open Catalog
set_option autoImplicit false

def exchange (p q : Person) (plankP plankQ : Prop) :=
  p = «rav» ∧ q = «shmuel-(amora)» ∧ (plankP ↔ ¬plankQ)

theorem resolution (a b : Prop) :
    exchange «rav» «shmuel-(amora)» a b ∧ b ↔ ¬a ∧ b := by
  unfold exchange
  grind

theorem anonymous :
    (∃ b : Prop, exchange «rav» «shmuel-(amora)» True b) ∧
    (∃ b : Prop, exchange «rav» «shmuel-(amora)» False b) := by
  refine ⟨⟨False,?_⟩,⟨True,?_⟩⟩ <;> simp [exchange]

end Talmud.WellAttribution
