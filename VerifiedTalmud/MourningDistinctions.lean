import VerifiedTalmud.Catalog

namespace Talmud.MourningDistinctions
open Catalog
set_option autoImplicit false

def observance (m j a : Prop) := (¬a ∧ (m ↔ j))

theorem conflict (m a : Prop) (x : observance m True a) (y : observance m False a) : False := by
  unfold observance at *
  grind

theorem resolve (m n a : Prop) : (observance m True a ∧ observance n False a) ↔ m ∧ ¬n ∧ ¬a := by
  unfold observance at *
  grind

end Talmud.MourningDistinctions
