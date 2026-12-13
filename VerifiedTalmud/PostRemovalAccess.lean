import VerifiedTalmud.Catalog

namespace Talmud.PostRemovalAccess
open Catalog
set_option autoImplicit false

def access (p : Person) (a e : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ (e ↔ a)) ∨ (p=«rabbi-yose-b-chalafta» ∧ e)

theorem difference (a e f : Prop) (h : access «rabbi-yehudah-b-ilai» a e) (k : access «rabbi-yose-b-chalafta» a f) : (f ∧ ¬e) ↔ ¬a := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold access at *
  grind

theorem shared (a e f : Prop) (h : access «rabbi-yehudah-b-ilai» a e) (k : access «rabbi-yose-b-chalafta» a f) : (e → f) ∧ ((e ∧ f) ↔ a) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold access at *
  grind

end Talmud.PostRemovalAccess
