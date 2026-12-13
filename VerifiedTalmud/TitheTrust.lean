import VerifiedTalmud.Catalog

namespace Talmud.TitheTrust
open Catalog
set_option autoImplicit false

def trust (p : Person) (f s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (s → f)

theorem coexist (f s : Prop) : (trust «rabbi-eliezer-b-hyrcanus» f s ∧ (f → s)) ↔ (f ↔ s) := by
  unfold trust at *
  grind

theorem counter (f s : Prop) : ((f → s) ∧ ¬trust «rabbi-eliezer-b-hyrcanus» f s) ↔ s ∧ ¬f := by
  unfold trust at *
  grind

end Talmud.TitheTrust
