import VerifiedTalmud.Catalog

namespace Talmud.ClearSight
open Catalog
set_option autoImplicit false

def travel (p : Person) (c n : Prop) := p=«rabbi-yose-b-chalafta» ∧ (¬c ∧ n)

theorem visibility (c n : Prop) : (n ∧ ¬travel «rabbi-yose-b-chalafta» c n) ↔ n ∧ c := by
  unfold travel at *
  grind

theorem necessity (c n : Prop) : (travel «rabbi-yose-b-chalafta» c n ↔ travel «rabbi-yose-b-chalafta» (¬c) n) ↔ ¬n := by
  unfold travel at *
  grind

end Talmud.ClearSight
