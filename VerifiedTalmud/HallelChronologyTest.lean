import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:9. Yose favors his son’s account against the David attribution by invoking earlier ritual song.
MODEL: Assume those rites required this Hallel and compare proposed dates of first use with two ritual occasions. No historical chronology is proved.
-/
namespace Talmud.HallelChronologyTest
open Catalog

def test (v : Person) (origin passover lulav : Nat) := v=«rabbi-yose-b-chalafta» ∧ origin≤passover ∧ origin≤lulav

theorem criterion (o p l : Nat) :
    test «rabbi-yose-b-chalafta» o p l ↔ o≤min p l := by
  simp [test] at * <;> grind

theorem boundary (a b p l : Nat) (_h : test «rabbi-yose-b-chalafta» a p l) (_k : ¬test «rabbi-yose-b-chalafta» b p l) :
    a<b ∧ (p<b ∨ l<b) := by
  simp [test] at * <;> grind

end Talmud.HallelChronologyTest
