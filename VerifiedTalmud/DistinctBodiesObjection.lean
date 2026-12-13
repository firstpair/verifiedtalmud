import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 14a:7-9. Rabban Gamliel and Rabbi Yehoshua propose an inference to three names, challenged by the separate subjects in the precedent.
MODEL: Construct a countermodel counting only distinct subjects versus one also counting distinct grounds. Use the larger count only to exhibit logical independence.
-/
namespace Talmud.DistinctBodiesObjection
open Catalog

def test (v w : Person) (b g n : Nat) := v=«rabban-gamliel» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ (n=b ∨ n=max b g)

theorem criterion (b g : Nat) :
    (∀ n, test «rabban-gamliel» «rabbi-yehoshua-b-hananyah» b g n → n=b) ↔ g≤b := by
  constructor
  · intro h
    have k := h (max b g) (by simp [test])
    omega
  · simp [test] <;> grind

theorem boundary :
    test «rabban-gamliel» «rabbi-yehoshua-b-hananyah» 5 1 5 ∧ ¬test «rabban-gamliel» «rabbi-yehoshua-b-hananyah» 5 1 1 ∧ test «rabban-gamliel» «rabbi-yehoshua-b-hananyah» 1 3 1 ∧ test «rabban-gamliel» «rabbi-yehoshua-b-hananyah» 1 3 3 := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.DistinctBodiesObjection
