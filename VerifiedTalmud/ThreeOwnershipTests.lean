import VerifiedTalmud.Catalog

namespace Talmud.ThreeOwnershipTests
open Catalog
set_option autoImplicit false

def requirement (p : Person) (d t v l : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (l → d ∧ t ∧ v)

theorem late_change (d t v l : Prop) (x : requirement «rabbi-yehudah-b-ilai» d t v l) (h : d ∧ t ∧ ¬v) : ¬l ∧ (l → d ∧ t) := by
  unfold requirement at *
  grind

theorem strict (d t v : Prop) : (∀ l : Prop, (l → d ∧ t) → requirement «rabbi-yehudah-b-ilai» d t v l) ↔ (d ∧ t → v) := by
  unfold requirement at *
  constructor
  · intro h y
    exact ((h True (fun _ => y)).2 trivial).2.2
  · grind

end Talmud.ThreeOwnershipTests
