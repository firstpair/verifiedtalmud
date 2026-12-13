import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 6b:9-10. Abaye attributes the apparent exception to Rabbi Yose bar Yehuda, who treats warning as distinguishing inadvertence from intent.
MODEL: Model only the informational purpose. Expertise settles the issue in the cited case, and the enemy case is represented by an independent indication of intent. The model decides no penalties.
-/
namespace Talmud.DistinguishingIntent
open Catalog

def test (v w : Person) (k e i : Prop) := v=«abaye» ∧ w=«rabbi-yose-b-yehudah» ∧ ((k ∨ e → i))

theorem criterion (k i : Prop) :
    test «abaye» «rabbi-yose-b-yehudah» k False i ∧ ¬test «abaye» «rabbi-yose-b-yehudah» k True i ↔ ¬k ∧ ¬i := by
  simp [test,«abaye»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (k e : Prop) :
    (∀ i : Prop, test «abaye» «rabbi-yose-b-yehudah» k e i → i) ↔ k ∨ e := by
  constructor
  · intro h
    exact h (k ∨ e) ⟨rfl,rfl,id⟩
  · exact fun h _ q => q.2.2 h

end Talmud.DistinguishingIntent
