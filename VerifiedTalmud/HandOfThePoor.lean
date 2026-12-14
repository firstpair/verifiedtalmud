import VerifiedTalmud.Catalog

namespace Talmud.HandOfThePoor
open Catalog

/- SOURCE: Bava Kamma 36b:16–17.
MODELING: Treat Yosef’s court as able to receive in the beneficiaries’ stead in the reported pledge. Compare an alternative requiring physical presence. -/

def agency (p : Person) (pledged : Prop) (present : Prop) (court : Prop) (vested : Prop) := p=«rav-yosef-b-chiyya» ∧ (vested ↔ pledged ∧ (present ∨ court))

def physical (pledged : Prop) (present : Prop) (vested : Prop) := vested ↔ pledged ∧ present

theorem distinguishingCase (pledged : Prop) (present : Prop) (court : Prop) (vested : Prop) : agency «rav-yosef-b-chiyya» pledged present court vested → (¬physical pledged present vested ↔ pledged ∧ court ∧ ¬present) := by
  unfold agency physical at *
  grind

theorem inferenceFromVesting (pledged : Prop) (present : Prop) (court : Prop) (vested : Prop) : agency «rav-yosef-b-chiyya» pledged present court vested → vested → ¬present → pledged ∧ court := by
  unfold agency at *
  grind

end Talmud.HandOfThePoor
