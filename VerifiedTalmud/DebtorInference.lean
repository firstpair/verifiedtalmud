import VerifiedTalmud.Catalog

namespace Talmud.DebtorInference
open Catalog
set_option autoImplicit false

def collect (p : Person) (d l : Prop) := p=«rava» ∧ (d ∨ l)

theorem test (d : Prop) : (∀ l : Prop, collect «rava» d l) ↔ d := by
  constructor
  · intro h
    specialize h False
    unfold collect at h
    grind
  · intro h l
    unfold collect
    grind

theorem successor (d l : Prop) (h : collect «rava» d l) : (¬ collect «rava» d False ↔ ¬d) ∧ (¬d → l) ∧ (¬l → d) := by
  unfold collect at *
  grind

end Talmud.DebtorInference
