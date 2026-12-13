import VerifiedTalmud.Catalog

namespace Talmud.OathOnWheat
open Catalog

/- SOURCE: Shevuot 38b:4.
MODELING: In Rava's analogy the oath denies wheat alone, even though the claim lists three kinds. Compare its truth with a denial of the entire claim. -/

def narrow (p : Person) (wheat : Prop) := p=rava ∧ ¬wheat

def broad (wheat : Prop) (barley : Prop) (spelt : Prop) := ¬wheat ∧ ¬barley ∧ ¬spelt

theorem trueDenialAmidDebt (wheat : Prop) (barley : Prop) (spelt : Prop) : narrow rava wheat ∧ ¬broad wheat barley spelt ↔ ¬wheat ∧ (barley ∨ spelt) := by
  unfold narrow broad at *
  grind

theorem sensitivityToSpelt (wheat : Prop) (barley : Prop) : ¬(broad wheat barley True ↔ broad wheat barley False) ↔ narrow rava wheat ∧ ¬barley := by
  unfold narrow broad at *
  grind

end Talmud.OathOnWheat
