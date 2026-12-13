import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:1:17. Shimon ben Yoḥai extends accompaniment by the divine presence to every destination of exile.
MODEL: Treat destinations as predicates on arbitrary locations. The assertion is one way and does not exclude presence elsewhere.
-/
namespace Talmud.ExileAccompaniment
open Catalog

def test (v : Person) (exile presence : Nat → Prop) := v=«shimon-bar-yochai» ∧ ∀ n, exile n → presence n

theorem criterion (a b p : Nat → Prop) :
    test «shimon-bar-yochai» (fun n => a n ∨ b n) p ↔ test «shimon-bar-yochai» a p ∧ test «shimon-bar-yochai» b p := by
  simp [test] at * <;> grind

theorem boundary (a p q : Nat → Prop) :
    test «shimon-bar-yochai» a (fun n => p n ∧ q n) ↔ test «shimon-bar-yochai» a p ∧ test «shimon-bar-yochai» a q := by
  simp [test] at * <;> grind

end Talmud.ExileAccompaniment
