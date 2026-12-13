import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:6. Rabbi Yannai infers a death from a missing sign and confidence in the expected return. Study had detained the traveler.
MODEL: Test the inference with a possible delay and with an independent assumption that every arrival produces a visible sign.
-/
namespace Talmud.YannaiSignInference
open Catalog

def test (v : Person) (alive delayed arrives sign : Prop) := v=«rabbi-yannai» ∧ (alive ∧ ¬delayed → arrives) ∧ (arrives → sign) ∧ ¬sign

theorem criterion (l d a s : Prop) :
    test «rabbi-yannai» l d a s ↔ ¬s ∧ ¬a ∧ (l → d) := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) :
    (∀ l a s : Prop, test «rabbi-yannai» l d a s → ¬l) ↔ ¬d := by
  constructor
  · intro h k
    exact h True False False (by simp [test,k]) trivial
  · intro h l a s k
    simp [test] at k <;> grind

end Talmud.YannaiSignInference
