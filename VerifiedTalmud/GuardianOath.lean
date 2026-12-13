import VerifiedTalmud.Catalog

namespace Talmud.GuardianOath
open Catalog
set_option autoImplicit false

def reported (p : Person) (g w : Prop) := p=«rava» ∧ g ∧ w

theorem openCase (g w : Prop) (x : reported «rava» g w) : ∃ e : Prop, (e → g) ∧ ¬(w → e) := by
  unfold reported at x
  exact ⟨False, by grind⟩

theorem extra (g w : Prop) (x : reported «rava» g w) : ∃ e : Prop, (e → g) ∧ (w → e) := by
  unfold reported at x
  exact ⟨True, by grind⟩

end Talmud.GuardianOath
