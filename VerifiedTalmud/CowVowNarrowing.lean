import VerifiedTalmud.Catalog

namespace Talmud.CowVowNarrowing
open Catalog
set_option autoImplicit false

def restriction (p : Person) (o c n : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((o → c) ∧ ¬n)

theorem scope (o c n : Prop) (x : restriction «rabbi-yehudah-b-ilai» o c n) (k : o) : c ∧ ¬n := by
  unfold restriction at *
  grind

theorem limit (o n : Prop) (h : restriction «rabbi-yehudah-b-ilai» o False n) : ¬o ∧ ¬n := by
  unfold restriction at *
  grind

end Talmud.CowVowNarrowing
