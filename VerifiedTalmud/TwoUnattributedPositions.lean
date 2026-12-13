import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 57a:1. The answer identifies each anonymous interlocutor with the named speaker of the other report.
MODEL: Track a single issue across both reports. Let a and b be the positions named for Shimon and Yose and x and y the corresponding first speakers. Do not count anonymous references as new speakers.
-/
namespace Talmud.TwoUnattributedPositions
open Catalog

def test (v w : Person) (a b x y : Prop) := v=«shimon-bar-yochai» ∧ w=«rabbi-yose-b-chalafta» ∧ ((x ↔ b) ∧ (y ↔ a))

theorem criterion (a b x y : Prop) (h : test «shimon-bar-yochai» «rabbi-yose-b-chalafta» a b x y) :
    ((x ↔ y) ↔ (a ↔ b)) ∧ ((x ↔ a) ↔ (y ↔ b)) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a b x y : Prop) (h : test «shimon-bar-yochai» «rabbi-yose-b-chalafta» a b x y) :
    (test «shimon-bar-yochai» «rabbi-yose-b-chalafta» a b y x ↔ (a ↔ b)) ∧ test «shimon-bar-yochai» «rabbi-yose-b-chalafta» b a y x := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.TwoUnattributedPositions
