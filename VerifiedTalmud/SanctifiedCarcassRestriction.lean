import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 156b:10. Zeiri’s restriction of the contrary ruling to consecrated animals supports Rabbi Shimon.
MODEL: Use two possible bars to moving the animal, consecration and a broad set-aside rule. Treat the inference as testing the latter against Zeiri’s ordinary-animal permission.
-/
namespace Talmud.SanctifiedCarcassRestriction
open Catalog

def test (v w : Person) (c s : Prop) := v=«zeiri» ∧ w=«shimon-bar-yochai» ∧ (¬c ∧ ¬s)

theorem criterion (c s : Prop) :
    test «zeiri» «shimon-bar-yochai» False s ∧ ¬test «zeiri» «shimon-bar-yochai» c s ↔ c ∧ ¬s := by
  simp [test,«zeiri»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c : Prop) :
    (test «zeiri» «shimon-bar-yochai» c True ↔ test «zeiri» «shimon-bar-yochai» c False) ↔ c := by
  simp [test,«zeiri»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SanctifiedCarcassRestriction
