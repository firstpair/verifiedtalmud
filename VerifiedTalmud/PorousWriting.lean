import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108a:2. Abaye explains why identifying skin alone does not establish suitability for writing. Gaps crossed by ink are disregarded.
MODEL: Count pores and the subset spanned by ink, holding other requirements fixed.
-/
namespace Talmud.PorousWriting
open Catalog

def test (v : Person) (holes crossed : Nat) := v=«abaye» ∧ holes≤crossed

theorem union (a b c d : Nat) (h : b≤a) (k : d≤c) :
    test «abaye» (a+c) (b+d) ↔ test «abaye» a b ∧ test «abaye» c d := by
  simp [test] at * <;> omega

theorem repair (a b n : Nat) :
    test «abaye» a (b+n) ↔ a-b≤n := by
  simp [test] at * <;> omega

end Talmud.PorousWriting
