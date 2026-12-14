import VerifiedTalmud.Catalog

namespace Talmud.FestivalCompletion
open Catalog
set_option autoImplicit false

def routes (p : Person) (a n c : Prop) := p=«rabbi-meir» ∧ (a ∧ n ∨ c)

theorem comparison (a n c : Prop) : (routes «rabbi-meir» a n c ↔ (a ∨ c)) ↔ (a ∧ ¬c → n) := by
  unfold routes at *
  grind

theorem start (n c : Prop) : (routes «rabbi-meir» True n c ∧ ¬routes «rabbi-meir» False n c) ↔ n ∧ ¬c := by
  unfold routes at *
  grind

end Talmud.FestivalCompletion
