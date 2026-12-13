import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 7a:17. Rabbi Shmuel bar Nahmani transmits Rabbi Yonatan’s opposing consequences of true and untrue judgment.
MODEL: For one decision distinguish bringing about presence and causing withdrawal. The homily supplies two implications. Examine separately the extra assumption that the effects cannot coincide.
-/
namespace Talmud.TruthfulJudgmentConsequences
open Catalog

def test (v w : Person) (t p d : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ w=«rabbi-yonatan» ∧ ((t → p) ∧ (¬t → d))

theorem criterion (t p d : Prop) (h : test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» t p d) (q : ¬(p ∧ d)) :
    (p ↔ t) ∧ (d ↔ ¬t) := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yonatan»] at * <;> grind

theorem boundary (p d : Prop) :
    test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» True p d ∧ test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» False p d ↔ p ∧ d := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yonatan»] at * <;> grind

end Talmud.TruthfulJudgmentConsequences
