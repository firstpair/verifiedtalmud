import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 111a:14. Rabbah and Rav Yosef describe absorption of worthy people and the discussion rejects a lineage interpretation.
MODEL: Test whether absorption could always be toward strictly higher lineage rank. Compare the two directed steps with the stated separate ordering, independently of burial practice.
-/
namespace Talmud.AbsorptionRankConflict
open Catalog

def test (v w : Person) (o b i : Nat) := v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∧ (o<b ∧ b<i)

theorem criterion (o b i : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» o b i) :
    o<i ∧ ¬(o<i ∧ i<b) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (o b i : Nat) (h : o<i) (q : i<b) :
    test «rabbah-b-nachmani» «rav-yosef-b-chiyya» o i b ∧ ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» o b i ∧ o+2≤b := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.AbsorptionRankConflict
