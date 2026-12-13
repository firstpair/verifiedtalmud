import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30b:6. Rabbi Shimon ben Yohai accepts a candidate for fellowship before completion of instruction regardless of private practice.
MODEL: Model the timing of admission a relative to instruction t and whether private observance was seen. Select the anonymous order with flag b.
-/
namespace Talmud.PrivatePracticeAdmission
open Catalog

def test (v : Person) (b p : Prop) (a t : Nat) := v=«shimon-bar-yochai» ∧ ((b → ((p → a<t) ∧ (¬p → t<a))) ∧ (¬b → a<t))

theorem criterion (p : Prop) (a t : Nat) :
    test «shimon-bar-yochai» False p a t ∧ ¬test «shimon-bar-yochai» True p a t ↔ ¬p ∧ a<t := by
  simp [test] at * <;> grind

theorem boundary (a t : Nat) :
    (test «shimon-bar-yochai» True True a t ↔ test «shimon-bar-yochai» True False a t) ↔ a=t := by
  simp [test] at * <;> grind

end Talmud.PrivatePracticeAdmission
