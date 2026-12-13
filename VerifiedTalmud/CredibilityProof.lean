import VerifiedTalmud.Catalog

namespace Talmud.CredibilityProof
open Catalog
set_option autoImplicit false

def credible (p : Person) (claim support : Prop) :=
  claim ∧ (p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabban-gamliel» ∨ support)

theorem both (c s : Prop) :
    (credible «rabbi-eliezer-b-hyrcanus» c s ∧ credible «rabban-gamliel» c s ∧ ¬credible «rabbi-yehoshua-b-hananyah» c s) ↔ c ∧ ¬s := by
  have a : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  have b : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  unfold credible
  grind

theorem addition (c : Prop) : credible «rabbi-yehoshua-b-hananyah» c True ∧ ¬credible «rabbi-yehoshua-b-hananyah» c False ↔ c := by
  have a : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  have b : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  unfold credible
  grind

end Talmud.CredibilityProof
