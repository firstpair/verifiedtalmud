import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:11:7. Shimon restricts communal offerings to what Scripture fixed.
MODEL: Use this restriction as a necessary condition. Do not infer permission from prescription or impose the restriction on individuals.
-/
namespace Talmud.CommunalScriptureLimit
open Catalog

def test (v : Person) (publicGift fixed brought : Prop) := v=«shimon-bar-yochai» ∧ (publicGift ∧ brought → fixed)

theorem criterion (p b : Prop) :
    test «shimon-bar-yochai» p True b ∧ ¬test «shimon-bar-yochai» p False b ↔ p ∧ b := by
  simp [test] at * <;> grind

theorem boundary (f b : Prop) :
    test «shimon-bar-yochai» False f b ∧ ¬test «shimon-bar-yochai» True f b ↔ b ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.CommunalScriptureLimit
