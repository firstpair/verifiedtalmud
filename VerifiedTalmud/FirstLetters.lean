import VerifiedTalmud.Catalog

namespace Talmud.FirstLetters
open Catalog

/- SOURCE: Megillah 12b:12–13.
MODELING: Test Rava’s stated dependence as a necessary condition in a binary scenario model. No converse or wider historical causal rule is claimed. -/

def dependence (p : Person) (initialLetters : Prop) (remnant : Prop) := p=rava ∧ (¬initialLetters → ¬remnant)

theorem necessaryAntecedent (initialLetters : Prop) (remnant : Prop) : dependence rava initialLetters remnant → remnant → initialLetters := by
  unfold dependence at *
  grind

theorem noSufficiency  : dependence rava True True ∧ dependence rava True False := by
  unfold dependence at *
  grind

end Talmud.FirstLetters
