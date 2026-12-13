import VerifiedTalmud.Catalog

namespace Talmud.SidonCondition
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 7:5:1–2.
MODELING: Model the two reported two-hundred-zuz conditions after the man’s death. Assume exact payment by the named side and all other prerequisites. Express only cases with completed conditions. The separate Sidon garment case is not used to impose a monetary deadline. -/

inductive Contract where | divorce | betrothal
open Contract
def completed (p : Person) (c : Contract) (outgoing incoming : Nat) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧
    match c with
    | divorce => outgoing = 200
    | betrothal => incoming = 200

theorem reversal (a b : Nat) :
    completed «rabban-shimon-b-gamliel-(ii)» divorce a b ↔
      completed «rabban-shimon-b-gamliel-(ii)» betrothal b a := by
  simp [completed]

theorem oneDirection (a b : Nat) (sum : a+b = 200) :
    (completed «rabban-shimon-b-gamliel-(ii)» divorce a b ∨
     completed «rabban-shimon-b-gamliel-(ii)» betrothal a b)
    ↔ a = 0 ∨ b = 0 := by
  simp [completed]
  <;> omega

theorem grossInsufficient :
    ¬ ∃ f : Nat → Prop, ∀ a b, f (a+b) ↔
      completed «rabban-shimon-b-gamliel-(ii)» divorce a b := by
  rintro ⟨f,h⟩
  have a := h 0 200
  have b := h 200 0
  simp [completed] at a b
  contradiction

end Talmud.SidonCondition
