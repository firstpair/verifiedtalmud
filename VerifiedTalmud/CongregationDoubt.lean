import VerifiedTalmud.Catalog

namespace Talmud.CongregationDoubt
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:7.
MODELING: Treat certain membership as implying possibility. Compare the exclusion reported by Jeremiah with the stronger exclusion on possible membership. -/

def bar (p : Person) (certain : Prop) := p=«rabbi-yirmeyah» ∧ certain

def stronger (possible : Prop) := possible

theorem doubtCase (certain : Prop) (possible : Prop) : (certain → possible) → (¬(bar «rabbi-yirmeyah» certain ↔ stronger possible) ↔ possible ∧ ¬certain) := by
  unfold bar stronger at *
  grind

theorem agreementForResolvedCases (certain : Prop) (possible : Prop) : (possible → certain) → (certain → possible) → (¬bar «rabbi-yirmeyah» certain ↔ ¬stronger possible) := by
  unfold bar stronger at *
  grind

end Talmud.CongregationDoubt
