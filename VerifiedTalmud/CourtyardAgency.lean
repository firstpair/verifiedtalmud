import VerifiedTalmud.Catalog

namespace Talmud.CourtyardAgency
open Catalog
set_option autoImplicit false

def join (p : Person) (a b c : Prop) := p=«rav-ashi» ∧ (a ∧ b ∧ c)

theorem nontransitive (c : Prop) : (join «rav-ashi» True True c ↔ c) ∧ ¬ join «rav-ashi» True True False := by
  unfold join at *
  grind

theorem agency (a b : Prop) : (join «rav-ashi» a b True ∧ ¬ join «rav-ashi» a b False) ↔ a ∧ b := by
  unfold join at *
  grind

end Talmud.CourtyardAgency
