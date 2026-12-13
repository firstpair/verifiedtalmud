import VerifiedTalmud.Catalog

namespace Talmud.CollectionInAbsence
open Catalog

/- SOURCE: Ketubot 88a:9–10.
MODELING: Restrict to an absent obligor and two classes of claimant. Compare the Antioch limitation with Rav Nahman's extension reported by Rava, holding all other evidentiary conditions fixed. -/

def limited (ketubah : Prop) (oath : Prop) := ketubah ∧ oath

def extended (p : Person) (ketubah : Prop) (creditor : Prop) (oath : Prop) := p=«rav-nachman-b-yaakov» ∧ (ketubah ∨ creditor) ∧ oath

theorem extraRecovery (ketubah : Prop) (creditor : Prop) (oath : Prop) : extended «rav-nachman-b-yaakov» ketubah creditor oath ∧ ¬limited ketubah oath ↔ creditor ∧ oath ∧ ¬ketubah := by
  unfold limited extended at *
  grind

theorem oathRemainsEssential (ketubah : Prop) (creditor : Prop) (oath : Prop) : ketubah ∨ creditor → (¬extended «rav-nachman-b-yaakov» ketubah creditor oath ∧ ¬limited ketubah oath ↔ ¬oath) := by
  unfold limited extended at *
  grind

end Talmud.CollectionInAbsence
