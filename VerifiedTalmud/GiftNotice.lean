import VerifiedTalmud.Catalog

namespace Talmud.GiftNotice
open Catalog
set_option autoImplicit false

/-! Discoverability of the gift need not include its reward. -/
inductive Case where | radiance | bread | sabbath
def reported : Case → Option Person
  | .radiance => some «rabbi-hama-b-r-hanina»
  | _ => none
def apparent (c : Case) := c ≠ .bread
def rewardConcealed (c : Case) := c = .sabbath
def notice (known hidden : Prop) := ¬known ∨ hidden

theorem reconciliation (c : Case) :
    ¬notice (apparent c) (rewardConcealed c) ↔
    reported c = some «rabbi-hama-b-r-hanina» := by
  cases c <;> simp [notice,apparent,rewardConcealed,reported]

theorem residual (known hidden : Prop) :
    known ∧ notice known hidden ↔ known ∧ hidden := by
  unfold notice
  grind

theorem novelty (c : Case) :
    apparent c ∧ notice (apparent c) (rewardConcealed c) ↔ c = .sabbath := by
  cases c <;> simp [apparent,notice,rewardConcealed]

theorem visible_insufficient :
    ¬∃ f : Prop → Prop, ∀ c,
      f (apparent c) ↔ notice (apparent c) (rewardConcealed c) := by
  rintro ⟨f,k⟩
  have a := k .radiance
  have b := k .sabbath
  simp [apparent,notice,rewardConcealed] at a b
  contradiction

/-- The sign is intended to prompt an inquiry, not itself to
identify the giver without the child's account. -/
def indirect (mark asks child : Prop) := mark ∧ asks ∧ child
theorem channel (a b query answer : Prop) :
    (indirect a query answer ∧ ¬indirect b query answer) ↔
    a ∧ ¬b ∧ query ∧ answer := by
  unfold indirect
  grind

end Talmud.GiftNotice
