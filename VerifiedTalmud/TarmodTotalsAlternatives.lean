import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 16b:4-5. Rav Yosef and the Rabbis report two counts in Rabbah bar bar Hana’s name without assigning either number to a particular reporter.
MODEL: Track the arithmetic ambiguity only. Flag i counts the six thousand as included in the twelve thousand. Let n be the total and o those outside the subgroup.
-/
namespace Talmud.TarmodTotalsAlternatives
open Catalog

def test (v w : Person) (i : Prop) (n o : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«rabbah-bar-bar-chanah» ∧ (n=o+6000 ∧ ((i ∧ n=12000) ∨ (¬i ∧ n=18000)))

theorem criterion (i : Prop) (n o : Nat) (q : test «rav-yosef-b-chiyya» «rabbah-bar-bar-chanah» i n o) :
    (i ↔ o=6000) ∧ (¬i ↔ o=12000) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbah-bar-bar-chanah»] at * <;> grind

theorem boundary (n o x y : Nat) (h : test «rav-yosef-b-chiyya» «rabbah-bar-bar-chanah» True n o) (q : test «rav-yosef-b-chiyya» «rabbah-bar-bar-chanah» False x y) :
    x-n=6000 ∧ y=2*o ∧ 2*x=3*n := by
  simp [test,«rav-yosef-b-chiyya»,«rabbah-bar-bar-chanah»] at * <;> grind

end Talmud.TarmodTotalsAlternatives
