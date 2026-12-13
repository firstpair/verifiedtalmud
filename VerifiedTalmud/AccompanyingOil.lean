import VerifiedTalmud.Catalog

namespace Talmud.AccompanyingOil
open Catalog
set_option autoImplicit false

def reassign (p : Person) (i n a : Prop) := p=«rabbi-yannai» ∧ (¬i ∧ ¬n ∧ a)

theorem alternative (i n : Prop) : (reassign «rabbi-yannai» i n True ∧ ¬ reassign «rabbi-yannai» i n False) ↔ ¬i ∧ ¬n := by
  unfold reassign at *
  grind

theorem contrast (i n a : Prop) (x : reassign «rabbi-yannai» i n a) : ¬ reassign «rabbi-yannai» True n a ∧ ¬ reassign «rabbi-yannai» i True a ∧ a := by
  unfold reassign at *
  grind

end Talmud.AccompanyingOil
