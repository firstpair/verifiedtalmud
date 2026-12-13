import VerifiedTalmud.Catalog

namespace Talmud.EntryClause
open Catalog
set_option autoImplicit false

def effective (p : Person) (d e w : Nat) := p=«hillel» ∧ (d≤e ∧ e≤w)

theorem delay (d e w : Nat) (x : effective «hillel» d e w) : d≤w ∧ ¬ effective «hillel» d (w+1) w := by
  unfold effective at *
  grind

theorem gap (d e w : Nat) (x : d≤e) : d≤w ∧ ¬ effective «hillel» d e w ↔ d≤w ∧ w<e := by
  unfold effective at *
  grind

end Talmud.EntryClause
