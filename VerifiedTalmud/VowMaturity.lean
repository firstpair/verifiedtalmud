import VerifiedTalmud.Catalog

namespace Talmud.VowMaturity
open Catalog
set_option autoImplicit false

def valid (p : Person) (a v : Nat) := p=«rabbi-yehudah-b-ilai» ∨ p=«rabbi-yose-b-chalafta» ∧ v≤a

theorem window (a v : Nat) : (valid «rabbi-yehudah-b-ilai» a v ∧ ¬valid «rabbi-yose-b-chalafta» a v) ↔ a<v := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold valid at *
  grind

theorem transition (a v : Nat) : (¬valid «rabbi-yose-b-chalafta» a v ∧ valid «rabbi-yose-b-chalafta» (a+1) v) ↔ a+1=v := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold valid at *
  grind

end Talmud.VowMaturity
