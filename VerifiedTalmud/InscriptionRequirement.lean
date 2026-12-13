import VerifiedTalmud.Catalog

namespace Talmud.InscriptionRequirement
open Catalog

/- SOURCE: Makkot 21a:11.
MODELING: Model the questioned literal formula and the necessary condition in Rav Ashi's response from bar Kappara. Neither is encoded as a sufficient criterion. -/

def query (p : Person) (literal : Prop) (liable : Prop) := p=«rav-aha-b-rava» ∧ (liable → literal)

def answer (p : Person) (idol : Prop) (liable : Prop) := p=«rav-ashi» ∧ (liable → idol)

theorem differenceOfConditions (literal : Prop) (idol : Prop) (liable : Prop) : answer «rav-ashi» idol liable ∧ ¬query «rav-aha-b-rava» literal liable ↔ liable ∧ idol ∧ ¬literal := by
  unfold query answer at *
  grind

theorem disjointCases (literal : Prop) (idol : Prop) (liable : Prop) : ¬(literal ∧ idol) → (answer «rav-ashi» idol liable ∧ query «rav-aha-b-rava» literal liable ↔ ¬liable) := by
  unfold query answer at *
  grind

end Talmud.InscriptionRequirement
