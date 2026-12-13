import VerifiedTalmud.Catalog

namespace Talmud.ShekalimReaderSplit
open Catalog

/- SOURCE: Megillah 29b:29.
MODELING: Model Isaac Nappaha's six readers up to Ki Tissa and one from that boundary. Test redistributing the seven while preserving at least one for each portion. Abaye's response falls beyond this side. -/

def plan (p : Person) (weekly : Nat) (special : Nat) (total : Nat) := p=«rabbi-yitzhak-nappaha» ∧ weekly=6 ∧ special=1 ∧ total=weekly+special

theorem maximalWeeklyShare (weekly : Nat) (special : Nat) (total : Nat) : plan «rabbi-yitzhak-nappaha» weekly special total → ∀ u v, 0<v → u+v=total → u≤weekly := by
  unfold plan at *
  grind

theorem tradeoff (weekly : Nat) (special : Nat) (total : Nat) : plan «rabbi-yitzhak-nappaha» weekly special total → ∀ u v, special<v → u+v=total → weekly-u=v-special ∧ u≤5 := by
  unfold plan at *
  grind

end Talmud.ShekalimReaderSplit
