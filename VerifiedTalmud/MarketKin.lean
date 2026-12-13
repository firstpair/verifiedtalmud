import VerifiedTalmud.Catalog

namespace Talmud.MarketKin
open Catalog
set_option autoImplicit false

def recognition (p : Person) (k r u : Prop) := p=«rav-chisda» ∧ (k ∧ ¬r ∧ (u → r))

theorem publicKnowledge (k r u : Prop) (h : recognition «rav-chisda» k r u) : ¬u ∧ ¬(k → r) := by
  unfold recognition at *
  grind

theorem witness (k r u : Prop) (h : recognition «rav-chisda» k r u) (x : Prop) (a : x → r) : ¬x ∧ ¬(k → x) := by
  unfold recognition at *
  grind

end Talmud.MarketKin
