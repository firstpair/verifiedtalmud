import VerifiedTalmud.Catalog

namespace Talmud.PersonalLoaf
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:2:6.
MODELING: Compare Meir’s two formulas for consumption. Personal denotes dedication only upon the speaker. Leave warming under a general vow unanswered. -/

def account (p : Person) (personal : Prop) (other : Prop) (liable : Prop) (redeem : Prop) := p=«rabbi-meir» ∧ (liable ↔ ¬personal ∨ ¬other) ∧ (redeem ↔ ¬personal)

theorem thirdPartyTest (personal : Prop) (other : Prop) (liable : Prop) (redeem : Prop) : account «rabbi-meir» personal other liable redeem → other → (liable ↔ redeem) := by
  unfold account at *
  grind

theorem oneSidedCase (personal : Prop) (other : Prop) (liable : Prop) (redeem : Prop) : account «rabbi-meir» personal other liable redeem → (liable ∧ ¬redeem ↔ personal ∧ ¬other) := by
  unfold account at *
  grind

end Talmud.PersonalLoaf
