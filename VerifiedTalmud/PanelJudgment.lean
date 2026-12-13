import VerifiedTalmud.Catalog

namespace Talmud.PanelJudgment
open Catalog
set_option autoImplicit false

def panel (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a+b=70)

theorem tie (a b : Nat) (x : panel «rabbi-yehudah-b-ilai» a b) : (a=b ↔ a=35) ∧ a+1≠b := by
  unfold panel at *
  grind

theorem swing (a b : Nat) (x : panel «rabbi-yehudah-b-ilai» a b) : (a<b → a+1<b) ∧ (a≤b ∧ a+1>b ↔ a=b) := by
  unfold panel at *
  grind

end Talmud.PanelJudgment
