import VerifiedTalmud.Catalog

namespace Talmud.EmberInference
open Catalog

/- SOURCE: Berakhot 53b:6.
MODELING: Rav Hisda supplies the diagnostic criterion for the positive class. Compare the two blessing outcomes assuming the reported alternatives exhaust the coals in question. -/

def test (p : Person) (qualifies : Prop) (glowing : Prop) (blessing : Prop) := p=«rav-chisda» ∧ (glowing ↔ qualifies) ∧ (glowing → blessing) ∧ (¬glowing → ¬blessing)

theorem recoveringTheCriterion (qualifies : Prop) (glowing : Prop) (blessing : Prop) : test «rav-chisda» qualifies glowing blessing → (blessing ↔ qualifies) := by
  unfold test at *
  grind

theorem combinedFailure (qualifies : Prop) (glowing : Prop) (blessing : Prop) : test «rav-chisda» qualifies glowing blessing → ¬(qualifies ∧ blessing) → ¬glowing ∧ ¬qualifies ∧ ¬blessing := by
  unfold test at *
  grind

end Talmud.EmberInference
