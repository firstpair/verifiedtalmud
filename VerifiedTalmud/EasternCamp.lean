import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 105b:17. Rabbi Eliezer applies the outside-the-camp analogy to both three camps and the east of Jerusalem.
MODEL: Treat direction and the number of boundaries crossed as independent requirements.
-/
namespace Talmud.EasternCamp
open Catalog

def test (v : Person) (east : Prop) (crossed : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ east ∧ crossed≥3

theorem increment (e : Prop) (c : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» e (c+1) ∧ ¬test «rabbi-eliezer-b-hyrcanus» e c) ↔ e ∧ c=2 := by
  simp [test] at * <;> grind

theorem joint (e : Prop) (a b : Nat) :
    test «rabbi-eliezer-b-hyrcanus» e (min a b) ↔ test «rabbi-eliezer-b-hyrcanus» e a ∧ test «rabbi-eliezer-b-hyrcanus» e b := by
  simp [test] at * <;> grind

end Talmud.EasternCamp
