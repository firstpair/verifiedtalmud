import VerifiedTalmud.Catalog

namespace Talmud.AbsentWitnessAlternative
open Catalog

/- SOURCE: Kiddushin 65a:19–20.
MODELING: Rava challenges the asymmetric verdict. Test the reply with a self-binding claim of two absent witnesses. Assume confirmed evidence binds both and only the claimant is bound by a bare assertion. -/

def verdict (p : Person) (hisBar : Prop) (herBar : Prop) := p=rava ∧ hisBar ∧ ¬herBar

def evidence (claimsPair : Prop) (available : Prop) (hisBar : Prop) (herBar : Prop) := (hisBar ↔ claimsPair) ∧ (herBar ↔ claimsPair ∧ available)

theorem alternativeExplanation (claimsPair : Prop) (available : Prop) (hisBar : Prop) (herBar : Prop) : evidence claimsPair available hisBar herBar → (verdict rava hisBar herBar ↔ claimsPair ∧ ¬available) := by
  unfold verdict evidence at *
  grind

theorem reverseAsymmetryExcluded (claimsPair : Prop) (available : Prop) (hisBar : Prop) (herBar : Prop) : evidence claimsPair available hisBar herBar → herBar → hisBar ∧ ¬verdict rava hisBar herBar := by
  unfold verdict evidence at *
  grind

end Talmud.AbsentWitnessAlternative
