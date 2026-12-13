import VerifiedTalmud.Catalog

namespace Talmud.CommandedForm
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 13:3:4.
MODELING: Compare Jonah’s exclusion with Yose’s reversed wording and Ila’s criterion of correct performance. -/

def jonah (p : Person) (sin : Prop) (mitzvah : Prop) := p=«rabbi-yonah» ∧ (sin → ¬mitzvah)

def yose (sin : Prop) (mitzvah : Prop) := mitzvah → ¬sin

def ila (p : Person) (mitzvah : Prop) (proper : Prop) := p=«rabbi-ila-jerusalem» ∧ (mitzvah ↔ proper)

theorem logicalParity (sin : Prop) (mitzvah : Prop) : jonah «rabbi-yonah» sin mitzvah ↔ yose sin mitzvah := by
  unfold jonah yose at *
  grind

theorem performanceConsequence (sin : Prop) (mitzvah : Prop) (proper : Prop) : ila «rabbi-ila-jerusalem» mitzvah proper → jonah «rabbi-yonah» sin mitzvah → sin → ¬proper := by
  unfold jonah ila at *
  grind

end Talmud.CommandedForm
