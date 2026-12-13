import VerifiedTalmud.Catalog

namespace Talmud.TwoBondsWithoutRival
open Catalog

/- SOURCE: Yevamot 96b:7–8.
MODELING: Use Rava's counterexample to a rival-only account of the two-bond distinction. Treat release without marriage as the relevant outcome. -/

def caseRule (p : Person) (rival : Prop) (release : Prop) (marriage : Prop) := p=rava ∧ ¬rival ∧ release ∧ ¬marriage

def limited (rival : Prop) (release : Prop) (marriage : Prop) := release ∧ ¬marriage → rival

theorem distinguishingCase (rival : Prop) (release : Prop) (marriage : Prop) : caseRule rava rival release marriage → ¬limited rival release marriage := by
  unfold caseRule limited at *
  grind

theorem whatTheLimitationWouldRequire (rival : Prop) (release : Prop) (marriage : Prop) : ¬rival → release → (limited rival release marriage ↔ marriage) := by
  unfold limited at *
  grind

end Talmud.TwoBondsWithoutRival
