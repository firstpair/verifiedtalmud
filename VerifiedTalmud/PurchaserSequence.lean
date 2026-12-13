import VerifiedTalmud.Catalog

namespace Talmud.PurchaserSequence
open Catalog
set_option autoImplicit false

def waiver (p : Person) (divorced priorRefusal : Prop) :=
  divorced ∨ (p = «rabbi-meir» ∧ priorRefusal)

theorem switch (d r : Prop) :
    waiver «rabbi-meir» d r ∧ ¬waiver «rabbi-yehudah-b-ilai» d r ↔ ¬d ∧ r := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold waiver
  grind

theorem diagnostic (d r : Prop) :
    waiver «rabbi-meir» d r ∧ ¬waiver «rabbi-meir» d False ↔ ¬d ∧ r := by
  unfold waiver at *
  grind

end Talmud.PurchaserSequence
