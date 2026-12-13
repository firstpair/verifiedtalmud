import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 82b:5. Rabbi Nehorai contrasts support during youth alone with support continuing through old age.
MODEL: Use the two periods of his comparison as consecutive intervals, with no economic prediction.
-/
namespace Talmud.LaterLifeLearning
open Catalog

def test (v : Person) (youth later craft learning : Nat) := v=«rabbi-nehorai» ∧ craft=youth ∧ learning=youth+later

theorem criterion (y l c t : Nat) (h : test «rabbi-nehorai» y l c t) :
    t-c=l ∧ (c<t ↔ 0<l) := by
  simp [test] at * <;> grind

theorem boundary (y l c t k : Nat) (h : test «rabbi-nehorai» y l c t) :
    test «rabbi-nehorai» (y+k) (l-k) (c+k) t ↔ k≤l := by
  simp [test] at * <;> grind

end Talmud.LaterLifeLearning
