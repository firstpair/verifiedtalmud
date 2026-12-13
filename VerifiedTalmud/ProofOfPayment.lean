import VerifiedTalmud.Catalog

namespace Talmud.ProofOfPayment
open Catalog
set_option autoImplicit false

/-! Shevuot 6:2:1–5. Separate a stipulated means of proving
repayment from the credibility distinction about initiative.
The text does not decide every combination of the two questions. -/

inductive Terms where | noWitnessesRequired | specifiedPair

def sufficient {α : Type} (t : Terms) (x y : α) (present : α → Prop) :=
  t = .noWitnessesRequired ∨ (present x ∧ present y)

theorem unmet_term {α : Type} (x y : α) (present : α → Prop) :
    (sufficient .noWitnessesRequired x y present ∧ ¬ sufficient .specifiedPair x y present)
      ↔ ¬ present x ∨ ¬ present y := by
  unfold sufficient
  grind

theorem number_not_identity :
    ∃ p q : Bool → Nat, p false ≠ p true ∧ q false ≠ q true ∧
      sufficient .specifiedPair 1 2 (fun x => ∃ i, p i = x) ∧
      ¬ sufficient .specifiedPair 1 2 (fun x => ∃ i, q i = x) := by
  exact ⟨fun b => if b then 1 else 2,fun b => if b then 1 else 3,by simp [sufficient,Bool.exists_bool]⟩

inductive Action where | pay | swear
  deriving DecidableEq

/-- Bare assertion of fulfillment. The Marinus question concerns
a payment. The same distinction is then made for an oath. -/
inductive Interpretation where | absolute | qualified

def transmitted : Interpretation → Person
  | .absolute => «rabi»
  | .qualified => «rabbi-yochanan-b-napacha»

def credible (v : Interpretation) (a : Action) (voluntary : Action → Prop) :=
  v = .qualified ∧ voluntary a

def paymentCase (p : Person) (initiative : Person → Action → Prop) :=
  credible .qualified .pay (initiative p)

theorem qualification (i j : Interpretation) (h : transmitted i = «rabi»)
    (k : transmitted j = «rabbi-yochanan-b-napacha») (v : Action → Prop) :
    (credible j .pay v ∧ ¬ credible i .pay v) ↔ v .pay := by
  cases i <;> cases j <;>
    simp [transmitted,«rabi»,«rabbi-yochanan-b-napacha»,credible] at *

theorem missing_initiative :
    ¬ ∃ infer : Person → Prop, ∀ v, infer «rebbi-marinus» ↔ paymentCase «rebbi-marinus» v := by
  rintro ⟨test,k⟩
  exact ((k (fun _ _ => False)).mp ((k (fun _ _ => True)).mpr ⟨rfl,trivial⟩)).2

theorem independent_oath :
    ∃ v, paymentCase «rebbi-marinus» v ∧ ¬ credible .qualified .swear (v «rebbi-marinus») := by
  exact ⟨fun _ a => a = .pay,⟨rfl,rfl⟩,by simp [credible]⟩

theorem parallel (v : Action → Prop) (j : Interpretation)
    (k : transmitted j = «rabbi-yochanan-b-napacha») :
    (credible j .pay v ↔ credible j .swear v) ↔ (v .pay ↔ v .swear) := by
  cases j <;> simp [transmitted,«rabi»,«rabbi-yochanan-b-napacha»,credible] at *

end Talmud.ProofOfPayment
