import VerifiedTalmud.Catalog

namespace Talmud.HearingHours
open Catalog
set_option autoImplicit false

def rolling (p : Person) (h e : Nat) := (p=«rabbi-yose-b-yehudah» ∨ p=«rabbi-elazar-b-shimon») ∧ h≤e ∧ e<h+24

theorem extra (h e : Nat) (x : h<24) : (rolling «rabbi-yose-b-yehudah» h e ∧ 24≤e) ↔ 24≤e ∧ e-24<h := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold rolling at *
  grind

theorem tomorrow (h d : Nat) (x : h<24) : rolling «rabbi-elazar-b-shimon» h (24+d) ↔ d<h := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold rolling at *
  grind

end Talmud.HearingHours
