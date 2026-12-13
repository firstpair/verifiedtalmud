import VerifiedTalmud.Catalog

namespace Talmud.KnifeContact
open Catalog
set_option autoImplicit false

def impurity (p : Person) (c b t : Prop) := p=«rav-chisda» ∧ ((b ↔ c) ∧ (t ↔ b))

theorem contrast (c b t : Prop) (x : impurity «rav-chisda» c b t) : (t ↔ c) ∧ (¬c → ¬b ∧ ¬t) := by
  unfold impurity at *
  grind

theorem meat (c b t : Prop) (x : impurity «rav-chisda» c b t) : impurity «rav-chisda» (¬c) (¬b) (¬t) ∧ ¬impurity «rav-chisda» (¬c) (¬b) t := by
  unfold impurity at *
  grind

end Talmud.KnifeContact
