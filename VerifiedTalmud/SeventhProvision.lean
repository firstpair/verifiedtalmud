import VerifiedTalmud.Catalog

namespace Talmud.SeventhProvision
open Catalog
set_option autoImplicit false

def support (p : Person) (f r s : Prop) := p=«rabban-yochanan-b-zakkai» ∧ ((s ↔ ¬f ∧ ¬r))

theorem necessary (f r s : Prop) (x : support «rabban-yochanan-b-zakkai» f r s) (h : s) : ¬f ∧ ¬r ∧ ¬support «rabban-yochanan-b-zakkai» True r s ∧ ¬support «rabban-yochanan-b-zakkai» f True s := by
  unfold support at *
  grind

theorem isolate (f r : Prop) : (support «rabban-yochanan-b-zakkai» f r False ∧ support «rabban-yochanan-b-zakkai» (¬f) r True) ↔ f ∧ ¬r := by
  unfold support at *
  grind

end Talmud.SeventhProvision
