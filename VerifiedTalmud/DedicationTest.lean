import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 3:2:5. Yehoshua ben Levi limits the fifth to initial consecration. Mana explains why the Passover-money report is needed.
MODEL: Encode only a necessary condition for a surcharge. Test whether a second transaction can be a continuation if the surcharge is admitted.
-/
namespace Talmud.DedicationTest
open Catalog

def compatible (v : Person) (same surcharge : Prop) :=
  v = «rabbi-yehoshua-b-levi» ∧ (surcharge → ¬ same)

theorem decides (charged : Prop) :
    (∀ same, compatible «rabbi-yehoshua-b-levi» same charged → ¬ same) ↔ charged := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h True ⟨rfl, fun p => False.elim (hn p)⟩ trivial
  · intro h _ hp; exact hp.2 h

theorem separateFunds :
    ¬ ∀ a b, compatible «rabbi-yehoshua-b-levi» a True →
      compatible «rabbi-yehoshua-b-levi» b False → ¬ b := by
  intro h
  exact h False True (by simp [compatible]) (by simp [compatible]) trivial

theorem both (a b : Prop) :
    (compatible «rabbi-yehoshua-b-levi» a True ∧ compatible «rabbi-yehoshua-b-levi» b True)
      ↔ ¬ (a ∨ b) := by
  simp [compatible]

end Talmud.DedicationTest
