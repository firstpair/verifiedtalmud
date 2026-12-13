import VerifiedTalmud.Catalog

namespace Talmud.RollingEgg
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 13:7:3.
MODELING: Use the festival egg analogy, preserving Simeon son of Yannai’s indirect report through his sister. Test whether an action supports the egg without covering, or also covers it. The printed original says festival. -/

def permits (p : Person) (support : Prop) (cover : Prop) :=
 (p=«rebbi-simeon-b-rebbi-yannai» ∧ (support ∧ ¬cover)) ∨ (p=«shmuel-(amora)» ∧ (support ∨ cover))

theorem contrast (support : Prop) (cover : Prop) : permits «shmuel-(amora)» support cover ∧ ¬permits «rebbi-simeon-b-rebbi-yannai» support cover ↔ cover := by
  have ne : «rebbi-simeon-b-rebbi-yannai» ≠ «shmuel-(amora)» := by decide
  unfold permits; grind

theorem intersection (support : Prop) (cover : Prop) : permits «rebbi-simeon-b-rebbi-yannai» support cover ∧ permits «shmuel-(amora)» support cover ↔ support ∧ ¬cover := by
  have ne : «rebbi-simeon-b-rebbi-yannai» ≠ «shmuel-(amora)» := by decide
  unfold permits; grind

end Talmud.RollingEgg
