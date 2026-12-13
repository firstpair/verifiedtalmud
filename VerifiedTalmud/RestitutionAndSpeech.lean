import VerifiedTalmud.Catalog

namespace Talmud.RestitutionAndSpeech
open Catalog

/- SOURCE: Bava Metzia 58b:11.
MODELING: Model only Rabbi Shmuel bar Nahmani's restitution contrast among the reasons for greater seriousness of verbal wrongs. Monetary loss is removable by repayment, and no analogous repayment removes the verbal wrong. Allow a mixed case to test the distinction. -/

def contrast (p : Person) (verbal : Prop) (verbalOutstanding : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (verbalOutstanding ↔ verbal)

def unrepaired (money : Prop) (restored : Prop) (verbalOutstanding : Prop) := verbalOutstanding ∨ (money ∧ ¬restored)

theorem repaymentDecisive (verbal : Prop) (money : Prop) (verbalOutstanding : Prop) : contrast «rabbi-shmuel-b-nahmani» verbal verbalOutstanding → (unrepaired money False verbalOutstanding ∧ ¬unrepaired money True verbalOutstanding ↔ money ∧ ¬verbal) := by
  unfold contrast unrepaired at *
  grind

theorem survivalUnderRepayment (verbal : Prop) (money : Prop) (restored : Prop) (verbalOutstanding : Prop) : contrast «rabbi-shmuel-b-nahmani» verbal verbalOutstanding → restored → (unrepaired money restored verbalOutstanding ↔ verbal) := by
  unfold contrast unrepaired at *
  grind

end Talmud.RestitutionAndSpeech
