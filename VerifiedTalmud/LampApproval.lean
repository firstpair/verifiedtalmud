import VerifiedTalmud.Catalog

namespace Talmud.LampApproval
open Catalog
set_option autoImplicit false

def servant (p : Person) (a k i : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((i → a ∧ k))

theorem disavow (a k i : Prop) (x : servant «rav-yehudah-b-yechezkel» a k i) (q : a) (h : ¬k) : ¬i ∧ ¬(a → i) := by
  unfold servant at *
  grind

theorem limits (a k : Prop) : (servant «rav-yehudah-b-yechezkel» a k True ∧ servant «rav-yehudah-b-yechezkel» a k False) ↔ a ∧ k := by
  unfold servant at *
  grind

end Talmud.LampApproval
