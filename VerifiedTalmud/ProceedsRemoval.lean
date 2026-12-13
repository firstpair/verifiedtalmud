import VerifiedTalmud.Catalog

namespace Talmud.ProceedsRemoval
open Catalog
set_option autoImplicit false

def removal (p : Person) (persists money : Prop) :=
  ¬persists ∨ (p = «rabbi-meir» ∧ money)

theorem contested (p m : Prop) :
    removal «rabbi-meir» p m ∧ ¬removal «rabbi-meir» p False ↔ p ∧ m := by
  unfold removal
  grind

theorem inference (p : Prop) :
    (¬removal «rabbi-meir» p False → ¬removal «rabbi-meir» p True) ↔ ¬p := by
  unfold removal
  grind

end Talmud.ProceedsRemoval
