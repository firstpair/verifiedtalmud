import VerifiedTalmud.Catalog

namespace Talmud.TwoRequestsForKingship
open Catalog

/- SOURCE: Sanhedrin 20b:10.
MODELING: Use Eliezer's assessments of the two requests. Both mention judgment, so test its sufficiency as a discriminator. -/

def contrast (p : Person) (elders : Prop) (people : Prop) (judgment : Prop) := p=Person.eliezer ∧ elders ∧ ¬people ∧ judgment

def common (elders : Prop) (people : Prop) (judgment : Prop) := (elders ↔ judgment) ∧ (people ↔ judgment)

theorem sharedPhrase (elders : Prop) (people : Prop) (judgment : Prop) : contrast Person.eliezer elders people judgment → ¬common elders people judgment := by
  unfold contrast common at *
  grind

theorem anyAdditionalCriterion (elders : Prop) (people : Prop) (judgment : Prop) : contrast Person.eliezer elders people judgment → ∀ a b : Prop, ((elders ↔ judgment ∧ a) ∧ (people ↔ judgment ∧ b) ↔ a ∧ ¬b) := by
  unfold contrast at *
  grind

end Talmud.TwoRequestsForKingship
