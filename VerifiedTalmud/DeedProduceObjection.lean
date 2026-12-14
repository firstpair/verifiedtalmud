import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 15a:7-9. The objection compares Shmuel’s deed covering improvements and fruit with his rules for creditor and robbery.
MODEL: Treat the two cases as exhaustive and the deed as evidence of ordinary recovery only for the objection. The fruit restriction applies in the creditor case and the improvement restriction in the other.
-/
namespace Talmud.DeedProduceObjection
open Catalog

def test (v : Person) (c i f : Prop) := v=«shmuel-(amora)» ∧ ((c → ¬f) ∧ (¬c → ¬i))

theorem criterion (c i f : Prop) (q : test «shmuel-(amora)» c i f) (p : f) :
    ¬c ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i f : Prop) :
    (∃ c, test «shmuel-(amora)» c i f) ↔ ¬(i ∧ f) := by
  constructor
  · rintro ⟨c,h⟩
    unfold test at h
    grind
  · intro h
    exact ⟨i, by unfold test; grind⟩

end Talmud.DeedProduceObjection
