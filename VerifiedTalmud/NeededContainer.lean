import VerifiedTalmud.Catalog

namespace Talmud.NeededContainer
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:5:3.
MODELING: Shmuel bar Rav Yitzhak limits inclusion of the vessel in the contents to cases of necessity. Count a separate vessel liability as one unit and leave content liability as input. -/

def rule (p : Person) (contents : Nat) (total : Nat) (needed : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ ((needed ∧ total=contents) ∨ (¬needed ∧ total=contents+1))

theorem recoveringNecessity (contents : Nat) (total : Nat) (needed : Prop) : rule «rabbi-shmuel-b-yitzhak» contents total needed → (contents<total ↔ ¬needed) := by
  unfold rule at *
  grind

theorem equalTotals (contents : Nat) (total : Nat) (needed : Prop) : rule «rabbi-shmuel-b-yitzhak» contents total needed → needed → ∀ n, (rule «rabbi-shmuel-b-yitzhak» n total False ↔ n+1=contents) := by
  unfold rule at *
  grind

end Talmud.NeededContainer
