import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 4:4:2. A named seller distinguishes the Mishnah's cases. Yose requires an additional assurance that the principal will pay.
MODEL: the unreliable intermediary's report concerns the seller as instructed. Separate reliability under this test from the actual status of the produce.
-/
namespace Talmud.AgentPurchases
open Catalog

def basic (named followed : Prop) := named ∧ followed

def accepted (v : Person) (named followed direct : Prop) :=
  v = «rabbi-yose-b-chalafta» ∧ basic named followed ∧ direct

theorem disagreement (n f d : Prop) :
    (basic n f ∧ ¬accepted «rabbi-yose-b-chalafta» n f d) ↔
      n ∧ f ∧ ¬d := by
  simp [accepted,basic]
  grind

theorem paymentMatters (n f : Prop) :
    ¬(accepted «rabbi-yose-b-chalafta» n f True ↔
      accepted «rabbi-yose-b-chalafta» n f False) ↔ n ∧ f := by
  simp [accepted,basic]

theorem unreportedSubstitution :
    ¬∃ decideByPayment : Prop → Prop, ∀ d f,
      decideByPayment d ↔ accepted «rabbi-yose-b-chalafta» True f d := by
  rintro ⟨g,h⟩
  have a := h True True
  have b := h True False
  simp [accepted,basic] at a b
  grind

end Talmud.AgentPurchases
