import VerifiedTalmud.Catalog

namespace Talmud.DualIntention
open Catalog

/- SOURCE: Ketubot 74a:4.
MODELING: Yohanan’s necessary mutual intention. Distinguish a payment condition from intention to release. No general validity test. -/

def intent (p : Person) (he : Prop) (she : Prop) := p=«rabbi-yochanan-b-napacha» ∧ he ∧ she

theorem paymentMisclassification (he : Prop) (she : Prop) (paid : Prop) : paid ∧ ¬intent «rabbi-yochanan-b-napacha» he she ↔ paid ∧ (¬he ∨ ¬she) := by
  unfold intent at *
  grind

theorem unpaidExample (paid : Prop) : ¬paid → intent «rabbi-yochanan-b-napacha» True True ∧ ¬paid := by
  unfold intent at *
  grind

end Talmud.DualIntention
