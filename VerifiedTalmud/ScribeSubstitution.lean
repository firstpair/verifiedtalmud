import VerifiedTalmud.Catalog

namespace Talmud.ScribeSubstitution
open Catalog
set_option autoImplicit false

def risk (p : Person) (a d c : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((a ∧ d → c))

theorem exclude (a d c : Prop) (x : risk «rabbi-yose-b-chalafta» a d c) (h : d ∧ ¬c) : ¬a ∧ ¬(a ∨ c) := by
  unfold risk at *
  grind

theorem condition (a d : Prop) : (∃ c : Prop, risk «rabbi-yose-b-chalafta» a d c ∧ ¬c) ↔ (a → ¬d) := by
  unfold risk at *
  constructor
  · rintro ⟨c,h⟩
    grind
  · intro h
    exact ⟨False, by grind⟩

end Talmud.ScribeSubstitution
