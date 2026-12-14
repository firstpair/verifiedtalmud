import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 21b:20. Rabbi Eliezer excludes enclosed blood and the opening position distinguishes accompanying blood.
MODEL: Compare a rule counting all blood with the external-blood test on the enclosed piece. Treat Rabbi Eliezer’s exclusions as blocking the internal route and leave the subsequent tube debate open.
-/
namespace Talmud.EnclosedBloodInference
open Catalog

def test (v : Person) (i e : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (((i ∨ e) ∧ (i → e)))

theorem criterion (i e : Prop) :
    (i ∨ e) ∧ ¬test «rabbi-eliezer-b-hyrcanus» i e ↔ i ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (i e : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» i e ↔ test «rabbi-eliezer-b-hyrcanus» (¬i) e) ∧ ¬(test «rabbi-eliezer-b-hyrcanus» i e ↔ test «rabbi-eliezer-b-hyrcanus» i (¬e)) := by
  simp [test] at * <;> grind

end Talmud.EnclosedBloodInference
