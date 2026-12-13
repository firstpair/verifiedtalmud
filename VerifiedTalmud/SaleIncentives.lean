import VerifiedTalmud.Catalog

namespace Talmud.SaleIncentives
open Catalog
set_option autoImplicit false

/- Restrict to the scope of the economic explanations. No claim
   is made about actual human conduct or animal physiology. -/
def account (speaker : Person) (female owner fertilityLoss : Prop) :=
  speaker = «sheila-b-avina» ∧ female ∧ owner ∧ fertilityLoss

def extended (f o loss value wages : Prop) :=
  (o ∧ ((f ∧ loss) ∨ (¬f ∧ value))) ∨ (¬o ∧ wages)

theorem remainder (f o l v w : Prop) :
    extended f o l v w ∧ ¬account «sheila-b-avina» f o l ↔
      (o ∧ ¬f ∧ v) ∨ (¬o ∧ w) := by
  unfold extended account
  grind

theorem need_role (g : Prop → Prop) :
    ¬∀ o w, extended True o True False w ↔ g True := by
  intro h
  have a := h True False
  have b := h False False
  simp [extended] at a b
  exact b a

end Talmud.SaleIncentives
