import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 112a:9. Rabbi Yehuda distinguishes inner and outer strap loss where the first view treats single breaks alike.
MODEL: Compare sandals with exactly one broken strap each. Count those retaining existing impurity.
-/
namespace Talmud.SandalStrapDistinction
open Catalog

def test (v : Person) (inner outer total retained : Nat) := v=«rabbi-yehudah-b-ilai» ∧ total=inner+outer ∧ retained=inner

theorem criterion (i o t r : Nat) (h : test «rabbi-yehudah-b-ilai» i o t r) :
    t-r=o ∧ (2*r<t ↔ i<o) := by
  simp [test] at * <;> grind

theorem boundary (i o t r : Nat) (h : test «rabbi-yehudah-b-ilai» i o t r) :
    test «rabbi-yehudah-b-ilai» o i t r ↔ i=o := by
  simp [test] at * <;> grind

end Talmud.SandalStrapDistinction
