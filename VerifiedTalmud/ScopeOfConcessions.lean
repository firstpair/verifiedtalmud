import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfConcessions
open Catalog

/- SOURCE: Bekhorot 18b:17–19.
MODELING: Reconstruct two hypothetical restrictions on Akiva's dissent from Tarfon. Paired means the candidates came from one mother. BothNew marks the two previously nonbearing mothers. Do not adopt either limitation. -/

def singleMother (p : Person) (paired : Prop) (dissents : Prop) := p=Person.akiva ∧ (dissents → paired)

def bothMothers (paired : Prop) (bothNew : Prop) (dissents : Prop) := dissents → paired ∨ bothNew

theorem middleExample (paired : Prop) (bothNew : Prop) (dissents : Prop) : bothMothers paired bothNew dissents ∧ ¬singleMother Person.akiva paired dissents ↔ dissents ∧ ¬paired ∧ bothNew := by
  unfold singleMother bothMothers at *
  grind

theorem whyAThirdCase (paired : Prop) (bothNew : Prop) (dissents : Prop) : ¬paired → ¬bothNew → dissents → ¬singleMother Person.akiva paired dissents ∧ ¬bothMothers paired bothNew dissents ∧ singleMother Person.akiva True dissents ∧ bothMothers True bothNew dissents := by
  unfold singleMother bothMothers at *
  grind

end Talmud.ScopeOfConcessions
