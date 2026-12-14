import VerifiedTalmud.Catalog

namespace Talmud.ChainAlternatives
open Catalog

/- SOURCE: Shabbat 52a:9.
MODELING: The wrapped case is an alternative to actual leading. Restrict comparison to this equipment question. -/

def eitherMode (p : Person) (led : Prop) (wrapped : Prop) := p=«rav-huna» ∧ (led ∨ wrapped)

def leading (p : Person) (led : Prop) := p=«shmuel-(amora)» ∧ led

theorem distinguishingCase (led : Prop) (wrapped : Prop) : ¬(eitherMode «rav-huna» led wrapped ↔ leading «shmuel-(amora)» led) ↔ wrapped ∧ ¬led := by
  unfold eitherMode leading at *
  grind

theorem jointExclusion (led : Prop) (wrapped : Prop) : ¬eitherMode «rav-huna» led wrapped ∧ ¬leading «shmuel-(amora)» led ↔ ¬led ∧ ¬wrapped := by
  unfold eitherMode leading at *
  grind

end Talmud.ChainAlternatives
