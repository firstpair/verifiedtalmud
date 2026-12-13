import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 36a:2-7. Rabbi Ammi exempts court-imposed oaths from the utterance category. The discussion separates monetary denial from other false oaths.
MODEL: Compare otherwise qualifying false oaths in the utterance category alone. Do not extend the exemption to guilt offerings.
-/
namespace Talmud.JudicialOaths
open Catalog

def test (v : Person) (monetary judicial : Prop) := ¬monetary ∧ (v=«rabbi-ammi» → ¬judicial)

theorem scope (m j : Prop) :
    (¬m ∧ ¬test «rabbi-ammi» m j) ↔ ¬m ∧ j := by
  simp [test] at * <;> grind

theorem ambiguous (m j : Prop) (h : ¬test «rabbi-ammi» m j) :
    (¬j → m) ∧ (¬m → j) := by
  simp [test] at * <;> grind

end Talmud.JudicialOaths
