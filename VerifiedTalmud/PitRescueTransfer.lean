import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 117b:5-6. The two positions on the second animal in the pit may depend on different grounds missing from the barrel.
MODEL: Track only whether each cited rationale applies, the ability to feed in place for the restriction and animal distress for the concession. Absence of a ground is not the opposite ruling.
-/
namespace Talmud.PitRescueTransfer
open Catalog

def test (v : Person) (f d : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ f ∨ v=«rabbi-yehoshua-b-hananyah» ∧ d

theorem criterion (f d : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» f d ∧ ¬test «rabbi-yehoshua-b-hananyah» f d ↔ ¬(f ∨ d) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (f d : Prop) :
    test «rabbi-eliezer-b-hyrcanus» f d ∧ test «rabbi-yehoshua-b-hananyah» f d ↔ ¬test «rabbi-eliezer-b-hyrcanus» (¬f) (¬d) ∧ ¬test «rabbi-yehoshua-b-hananyah» (¬f) (¬d) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.PitRescueTransfer
