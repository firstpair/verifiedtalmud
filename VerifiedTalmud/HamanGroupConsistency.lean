import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 15b:17-18. Rav divides Haman’s thirty sons into three tens. The Rabbis instead count seventy at the doors.
MODEL: Retain the first two disjoint tens as a conditional comparison. Do not attribute that retention or a new total to the Rabbis.
-/
namespace Talmud.HamanGroupConsistency
open Catalog

def test (v : Person) (father : Person) (total soliciting : Nat) := v=«rav» ∧ father=«haman» ∧ total=10+10+soliciting

theorem criterion (t s : Nat) (_h : test «rav» «haman» t s) :
    t=30 ↔ s=10 := by
  simp [test,«rav»,«haman»] at * <;> grind

theorem boundary (t : Nat) (_h : test «rav» «haman» t 70) :
    t=90 ∧ ¬test «rav» «haman» 30 70 := by
  simp [test,«rav»,«haman»] at * <;> grind

end Talmud.HamanGroupConsistency
