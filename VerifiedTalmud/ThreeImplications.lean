import VerifiedTalmud.Catalog

namespace Talmud.ThreeImplications
open Catalog

/- SOURCE: Niddah 42a:4–10.
MODELING: Use the first reconstruction of Rav Shmuel bar Bisna's dilemma about Rabbi Shimon. Track whether the emission classification applies for internal impurity, negating the count, and any quantity. The two options keep the latter pair together, without deciding which is correct. -/

def narrow (p : Person) (inside : Prop) (interrupts : Prop) (anyAmount : Prop) := p=«shimon-bar-yochai» ∧ ¬inside ∧ interrupts ∧ anyAmount

def uniform (p : Person) (inside : Prop) (interrupts : Prop) (anyAmount : Prop) := p=«shimon-bar-yochai» ∧ ¬inside ∧ ¬interrupts ∧ ¬anyAmount

theorem exhaustionCriterion (inside : Prop) (interrupts : Prop) (anyAmount : Prop) : (narrow «shimon-bar-yochai» inside interrupts anyAmount ∨ uniform «shimon-bar-yochai» inside interrupts anyAmount) ↔ ¬inside ∧ (interrupts ↔ anyAmount) := by
  unfold narrow uniform at *
  grind

theorem informationInOneResult (inside : Prop) (interrupts : Prop) : ¬inside → (narrow «shimon-bar-yochai» inside interrupts True ∨ uniform «shimon-bar-yochai» inside interrupts False) ∧ ¬(narrow «shimon-bar-yochai» inside interrupts True ∧ uniform «shimon-bar-yochai» inside interrupts False) := by
  unfold narrow uniform at *
  grind

end Talmud.ThreeImplications
