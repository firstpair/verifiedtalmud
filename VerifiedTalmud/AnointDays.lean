import VerifiedTalmud.Catalog

namespace Talmud.AnointDays
open Catalog
set_option autoImplicit false

def days (f s y a : Prop) := (s ∧ ¬y ∧ (a ↔ ¬f))

theorem intermediate (f s y a : Prop) (x : days f s y a) : ((a ↔ s) ↔ ¬f) ∧ ((a ↔ y) ↔ f) := by
  unfold days at *
  grind

theorem purpose (f s y a : Prop) (x : days f s y a) : days (¬f) s y (¬a) ∧ ¬days (¬f) s y a := by
  unfold days at *
  grind

end Talmud.AnointDays
