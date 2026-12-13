import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 101b:2-3. The first report assigns separate obligations to Yose the Galilean and one to Akiva. Ravin transmits a reversal.
MODEL: Count offerings for the single unwitting act in this report. Preserve both textual assignments.
-/
namespace Talmud.CoincidentDayReversal
open Catalog

def test (v : Person) (reversed : Prop) (count : Nat) := v=«rabbi-yose-hagelili» ∧ (reversed ∧ count=1 ∨ ¬reversed ∧ count=2) ∨ v=«rabbi-akiva» ∧ (reversed ∧ count=2 ∨ ¬reversed ∧ count=1)

theorem criterion (r : Prop) (a b : Nat) (_h : test «rabbi-yose-hagelili» r a) (_k : test «rabbi-akiva» r b) :
    a+b=3 ∧ (a<b ↔ r) := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem boundary (r : Prop) (a b : Nat) (_h : test «rabbi-yose-hagelili» r a) (_k : test «rabbi-akiva» r b) :
    test «rabbi-yose-hagelili» (¬r) b ∧ test «rabbi-akiva» (¬r) a ∧ a≠b := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.CoincidentDayReversal
