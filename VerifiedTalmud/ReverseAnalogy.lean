import VerifiedTalmud.Catalog

namespace Talmud.ReverseAnalogy
open Catalog

/- SOURCE: Zevachim 11a:23–25.
MODELING: Eliezer reverses Yehoshua’s analogy. Treat extension from the rest of the year as a common principle and distinguish the two directions of designation. The reverse conclusion is challenged, not adopted. -/

def transfer (p : Person) (common : Prop) (sourceOK : Prop) (targetOK : Prop) := p=Person.eliezer ∧ (common ∧ sourceOK ∧ ¬targetOK)

theorem criterion (common : Prop) (sourceOK : Prop) (targetOK : Prop) (h : sourceOK ∧ ¬targetOK) : ¬transfer Person.eliezer common sourceOK targetOK ↔ ¬common := by
  unfold transfer at *
  grind

theorem consequence (common : Prop) (sourceOK : Prop) (targetOK : Prop) (h : common ∧ ¬targetOK) : ¬transfer Person.eliezer common sourceOK targetOK ↔ ¬sourceOK := by
  unfold transfer at *
  grind

end Talmud.ReverseAnalogy
