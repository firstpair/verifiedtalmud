import VerifiedTalmud.Catalog

namespace Talmud.SuspendedBoundary
open Catalog
set_option autoImplicit false

def transfer (p : Person) (e s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ e ∨ p=«rabbi-yose-b-chalafta» ∧ s

theorem separation (e s : Prop) : (transfer «rabbi-yehudah-b-ilai» e s ∧ ¬transfer «rabbi-yose-b-chalafta» e s) ↔ e ∧ ¬s := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold transfer at *
  grind

theorem reverse (e s : Prop) : (transfer «rabbi-yose-b-chalafta» e s ∧ ¬transfer «rabbi-yehudah-b-ilai» e s) ↔ s ∧ ¬e := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold transfer at *
  grind

end Talmud.SuspendedBoundary
