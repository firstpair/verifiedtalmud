import VerifiedTalmud.Catalog

namespace Talmud.RiverSeizure
open Catalog
set_option autoImplicit false

def claim (p : Person) (f u l : Prop) := p=«rava» ∧ (f ∧ u ∧ l)

theorem current (f l : Prop) : (claim «rava» f True l ∧ ¬claim «rava» f False l) ↔ f ∧ l := by
  unfold claim at *
  grind

theorem timing (f b : Prop) : ¬claim «rava» f True False ∧ ¬ claim «rava» b True False := by
  unfold claim at *
  grind

end Talmud.RiverSeizure
