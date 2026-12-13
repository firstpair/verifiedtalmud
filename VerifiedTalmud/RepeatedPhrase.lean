import VerifiedTalmud.Catalog

namespace Talmud.RepeatedPhrase
open Catalog

/- SOURCE: Yevamot 55b:5–11.
MODELING: Rava asks about three occurrences. In the third case the final reply distinguishes a husband's objection alone from an independently qualifying act. Compare those two models of his stated objection. -/

def repeatedPhrase (p : Person) (objects : Prop) (qualifies : Prop) (alone : Prop) := p=rava ∧ (objects ∧ (alone ∨ qualifies))

theorem criterion (objects : Prop) (qualifies : Prop) : repeatedPhrase rava objects qualifies True ∧ ¬repeatedPhrase rava objects qualifies False ↔ objects ∧ ¬qualifies := by
  unfold repeatedPhrase at *
  grind

theorem consequence (objects : Prop) (qualifies : Prop) : ¬repeatedPhrase rava objects qualifies True ∧ ¬repeatedPhrase rava objects qualifies False ↔ ¬objects := by
  unfold repeatedPhrase at *
  grind

end Talmud.RepeatedPhrase
