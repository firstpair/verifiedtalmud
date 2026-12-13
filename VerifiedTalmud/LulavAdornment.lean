import VerifiedTalmud.Catalog

namespace Talmud.LulavAdornment
open Catalog

/- SOURCE: Sukkah 33a:13–15.
MODELING: Hold other fitness conditions fixed. Preferred denotes a recommendation to bind, independently of invalidity for omission. -/

def requirement (p : Person) (bound : Prop) (fit : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (fit ↔ bound)

def adornment (fit : Prop) (preferred : Prop) := preferred ∧ fit

theorem attributionTest (bound : Prop) (fit : Prop) (preferred : Prop) : adornment fit preferred ∧ ¬requirement «rabbi-yehudah-b-ilai» bound fit ↔ preferred ∧ fit ∧ ¬bound := by
  unfold requirement adornment at *
  grind

theorem compatibleReport (bound : Prop) (fit : Prop) (preferred : Prop) : adornment fit preferred → (requirement «rabbi-yehudah-b-ilai» bound fit ↔ bound) := by
  unfold requirement adornment at *
  grind

end Talmud.LulavAdornment
