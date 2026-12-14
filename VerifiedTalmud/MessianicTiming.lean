import VerifiedTalmud.Catalog

namespace Talmud.MessianicTiming
open Catalog
set_option autoImplicit false

def wish (p : Person) (d t : Nat) := p=«ulla» ∧ d<t ∨ p=«rav-yosef-b-chiyya» ∧ t≤d

theorem difference (d t : Nat) : wish «ulla» d t ↔ ¬wish «rav-yosef-b-chiyya» d t := by
  have distinct : «ulla» ≠ «rav-yosef-b-chiyya» := by decide
  unfold wish at *
  grind

theorem compatible (a b t : Nat) : (wish «ulla» a t ∧ wish «rav-yosef-b-chiyya» b t) ↔ a<t ∧ t≤b ∧ a<b := by
  have distinct : «ulla» ≠ «rav-yosef-b-chiyya» := by decide
  unfold wish at *
  grind

end Talmud.MessianicTiming
