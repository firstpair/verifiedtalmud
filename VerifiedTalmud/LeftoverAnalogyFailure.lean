import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 28a:1-2. Rabbi Yehuda’s inference from the shared prohibition on leaving over is challenged with two cases from his own rulings.
MODEL: Test a general implication from the shared prohibition to burning across the doubtful guilt offering and bird offering. Treat burial as excluding burning in this comparison.
-/
namespace Talmud.LeftoverAnalogyFailure
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((a → b) ∧ (c → d))

theorem criterion (a c : Prop) :
    (¬test «rabbi-yehudah-b-ilai» a False c False ↔ a ∨ c) ∧ (¬test «rabbi-yehudah-b-ilai» True False c False ∧ ¬test «rabbi-yehudah-b-ilai» a False True False) := by
  simp [test] at * <;> grind

theorem boundary (b d : Prop) :
    (test «rabbi-yehudah-b-ilai» True b True d ∧ ¬test «rabbi-yehudah-b-ilai» True b True False) ↔ b ∧ d := by
  simp [test] at * <;> grind

end Talmud.LeftoverAnalogyFailure
