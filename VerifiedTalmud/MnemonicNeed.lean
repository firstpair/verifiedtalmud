import VerifiedTalmud.Catalog

namespace Talmud.MnemonicNeed
open Catalog

/- SOURCE: Eruvin 54b:23.
MODELING: Apply Hisda’s necessary condition independently to two bodies of material. Lack of a sign blocks acquisition on this reading, while possession need not suffice. -/

def rule (p : Person) (firstLearned : Prop) (secondLearned : Prop) (firstSign : Prop) (secondSign : Prop) := p=«rav-chisda» ∧ (firstLearned → firstSign) ∧ (secondLearned → secondSign)

theorem jointShortfall (firstLearned : Prop) (secondLearned : Prop) (firstSign : Prop) (secondSign : Prop) : rule «rav-chisda» firstLearned secondLearned firstSign secondSign → ¬(firstSign ∧ secondSign) → ¬(firstLearned ∧ secondLearned) := by
  unfold rule at *
  grind

theorem insufficientConverse  : rule «rav-chisda» True False True True ∧ rule «rav-chisda» False True True True := by
  unfold rule at *
  grind

end Talmud.MnemonicNeed
