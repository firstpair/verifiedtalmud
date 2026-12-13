import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 20b:1-3. Rabbi Yehoshua’s alignment with Rabbi Shimon is defended by invoking an alternative transmission.
MODEL: Track whether substitution is effective for the burnt offering and whether the proposed alignment requires denial there. The flag selects the alternative report, not a final preference.
-/
namespace Talmud.AlternativeSubstitutionTradition
open Catalog

def test (v w : Person) (a r p : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ w=«shimon-bar-yochai» ∧ ((p ↔ ¬a) ∧ (r → ¬p))

theorem criterion (a p : Prop) :
    test «rabbi-yehoshua-b-hananyah» «shimon-bar-yochai» a True p ↔ a ∧ ¬p := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (r p : Prop) :
    test «rabbi-yehoshua-b-hananyah» «shimon-bar-yochai» False r p ∧ ¬test «rabbi-yehoshua-b-hananyah» «shimon-bar-yochai» True r p ↔ ¬r ∧ p := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«shimon-bar-yochai»] at * <;> grind

end Talmud.AlternativeSubstitutionTradition
