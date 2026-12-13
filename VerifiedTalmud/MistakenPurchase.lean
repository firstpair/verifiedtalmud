import VerifiedTalmud.Catalog

namespace Talmud.MistakenPurchase
open Catalog
set_option autoImplicit false

def plea (p : Person) (s e : Prop) := p=«rav» ∧ e ∨ p=«shmuel-(amora)» ∧ (s → ¬e)

theorem conflict (s : Prop) : (∃ e, plea «rav» s e ∧ plea «shmuel-(amora)» s e) ↔ ¬s := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  unfold plea
  constructor
  · grind
  · intro a
    exact ⟨True,by grind⟩

theorem undecided (s : Prop) : plea «shmuel-(amora)» s True ∧ plea «shmuel-(amora)» s False ↔ ¬s := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold plea at *
  grind

end Talmud.MistakenPurchase
