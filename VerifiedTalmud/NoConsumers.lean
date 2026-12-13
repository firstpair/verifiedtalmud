import VerifiedTalmud.Catalog

namespace Talmud.NoConsumers
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:9:1–2.
MODELING: Track only the distinction between an intrinsic defect and loss of all eligible consumers. Compare the case of each defect separately, without treating an ordinary valid offering as scheduled for disposal. -/

inductive Defect where | departed | impure | ownersImpure | ownersGone
open Defect

def intrinsic : Defect → Bool
  | departed | impure => true
  | _ => false
def immediate (p : Person) (x : Defect) :=
  intrinsic x = true ∨ p = «rabbi-yohanan-b-berokah»

theorem disagreement (x : Defect) :
    (immediate «rabbi-yohanan-b-berokah» x ∧ ¬immediate «rabbi-chiyya» x)
      ↔ x = ownersImpure ∨ x = ownersGone := by
  have h : «rabbi-chiyya» ≠ «rabbi-yohanan-b-berokah» := by decide
  cases x <;> simp [immediate,intrinsic,h]

theorem distinguish (x y : Defect) :
    (immediate «rabbi-chiyya» x ↔ immediate «rabbi-chiyya» y)
      ↔ intrinsic x = intrinsic y := by
  have h : «rabbi-chiyya» ≠ «rabbi-yohanan-b-berokah» := by decide
  cases x <;> cases y <;> simp [immediate,intrinsic,h]

theorem lostInformation :
    ¬∃ f : Prop → Prop, ∀ x, f (immediate «rabbi-yohanan-b-berokah» x)
      ↔ immediate «rabbi-chiyya» x := by
  rintro ⟨f,h⟩
  have k : «rabbi-chiyya» ≠ «rabbi-yohanan-b-berokah» := by decide
  have a := h impure
  have b := h ownersImpure
  simp [immediate,intrinsic,k] at a b
  contradiction

end Talmud.NoConsumers
