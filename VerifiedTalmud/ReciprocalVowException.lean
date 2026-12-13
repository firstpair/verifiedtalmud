import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 5a:1-2. Rabbi Yose ben Ḥanina treats the unqualified formula as bilateral. An express exception answers the unilateral example.
MODEL: Track restrictions in each direction under the initial reading only.
-/
namespace Talmud.ReciprocalVowException
open Catalog

def test (v : Person) (excepted first second : Prop) := v=«rabbi-yose-b-chanina» ∧ first ∧ (second ↔ ¬excepted)

theorem unilateral (e a b : Prop) (h : test «rabbi-yose-b-chanina» e a b) :
    ¬(a ↔ b) ↔ e := by
  simp [test] at * <;> grind

theorem identify (e f a b : Prop) (h : test «rabbi-yose-b-chanina» e a b) (k : test «rabbi-yose-b-chanina» f a b) :
    e ↔ f := by
  simp [test] at * <;> grind

end Talmud.ReciprocalVowException
