import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 2a:5-6. Rabbi Yehoshua ben Levi invokes a limit to the individual. The Gemara objects that partial replication falls short of the plot.
MODEL: Hold the personal result fixed. Test exact replication on descendants as well as the statutory limit.
-/
namespace Talmud.DescendantConstraint
open Catalog

def test (v : Person) (target applied : Prop) := v=«rabbi-yehoshua-b-levi» ∧ ¬applied ∧ (target ↔ applied)

theorem feasible (t : Prop) :
    (∃ a, test «rabbi-yehoshua-b-levi» t a) ↔ ¬t := by
  constructor
  · rintro ⟨a,h⟩; simp [test] at h; grind
  · intro h; exact ⟨False, by simp [test,h]⟩

theorem trade (a : Prop) :
    ¬test «rabbi-yehoshua-b-levi» True a ∧ (¬a ↔ ¬(True ↔ a)) := by
  simp [test] at * <;> grind

end Talmud.DescendantConstraint
