import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 157a:2. Rabbi Judah reports parallel contrasts about deathbed instructions and acquisition on another’s behalf.
MODEL: Use the first flag for the Sabbath instruction instead of weekday, and the second for a minor instead of an adult. Compare the paired outcomes together.
-/
namespace Talmud.DeathbedParallelExtension
open Catalog

def test (v : Person) (s m a b : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (s ↔ a) ∧ (m ↔ b) ∨ v=«rabbi-yehoshua-b-hananyah» ∧ a ∧ b

theorem criterion (s m a b : Prop) :
    test «rabbi-eliezer-b-hyrcanus» s m a b ∧ test «rabbi-yehoshua-b-hananyah» s m a b ↔ s ∧ m ∧ a ∧ b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (s m a b : Prop) (h : test «rabbi-eliezer-b-hyrcanus» s m a b) :
    ¬test «rabbi-yehoshua-b-hananyah» s m a b ↔ ¬s ∨ ¬m := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.DeathbedParallelExtension
