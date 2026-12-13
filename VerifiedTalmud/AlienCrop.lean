import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 7:3:1. Yose and Simeon require ownership. Akiva's Sabbatical example is cited for the rule.
MODEL: Test necessary ownership only. Treat the vineyard’s produce as ownerless in the stated case per :5.
-/
namespace Talmud.AlienCrop
open Catalog

def eligible (v : Person) (title sabbatical : Prop) :=
  ((v = «rabbi-yose-b-chalafta» ∨ v = «shimon-bar-yochai» ∨ v=«rabbi-akiva») → title ∧ ¬sabbatical)

theorem sharedBlock (t s : Prop) :
    (¬eligible «rabbi-yose-b-chalafta» t s ∧ ¬eligible «shimon-bar-yochai» t s) ↔
    (¬t ∨ s) := by
  simp [eligible]; grind

theorem inferYear (s : Prop) :
    (∀ t, ¬ eligible «rabbi-akiva» t s) ↔ s := by
  simp [eligible]
  exact ⟨fun h => h True trivial, fun h _ _ => h⟩

end Talmud.AlienCrop
