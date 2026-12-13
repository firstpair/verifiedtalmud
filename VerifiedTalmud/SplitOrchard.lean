import VerifiedTalmud.Catalog

namespace Talmud.SplitOrchard
open Catalog
set_option autoImplicit false

def owners (p : Person) (s t a : Prop) := p=«rabbi-chiyya» ∧ ((s → a) ∧ (t → a))

theorem counterexample (s t a : Prop) (x : owners «rabbi-chiyya» s t a) (q : s ∨ t) (h : ¬(s ∧ t)) : a ∧ ¬(s ↔ t) := by
  unfold owners at *
  grind

theorem ownership (a : Prop) : (owners «rabbi-chiyya» True False a ∧ owners «rabbi-chiyya» False True a) ↔ a := by
  unfold owners at *
  grind

end Talmud.SplitOrchard
