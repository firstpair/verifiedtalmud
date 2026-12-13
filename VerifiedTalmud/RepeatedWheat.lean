import VerifiedTalmud.Catalog

namespace Talmud.RepeatedWheat
open Catalog
set_option autoImplicit false

def denial (p : Person) (k l m : Prop) := p=«rabbi-yirmeyah» ∧ ((k ∨ l → m))

theorem places (k l m : Prop) (x : denial «rabbi-yirmeyah» k l m) (q : ¬m) : ¬k ∧ ¬l := by
  unfold denial at *
  grind

theorem undecided (k l : Prop) : (denial «rabbi-yirmeyah» k l True ∧ denial «rabbi-yirmeyah» k l False) ↔ ¬k ∧ ¬l := by
  unfold denial at *
  grind

end Talmud.RepeatedWheat
