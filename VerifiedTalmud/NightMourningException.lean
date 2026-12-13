import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 99b:10-11. Rabbi Shimon argues from the Paschal meal and the discussion excepts it from the restriction on sending offerings.
MODEL: Test compatibility of a Torah-level prohibition t, the unqualified sending ban b, and the observed night meal m. Assume the meal requires transmission and is precluded by either ban.
-/
namespace Talmud.NightMourningException
open Catalog

def test (v : Person) (t b m : Prop) := v=«shimon-bar-yochai» ∧ ((m → ¬t) ∧ (b → ¬m))

theorem criterion (t b : Prop) :
    test «shimon-bar-yochai» t b True ↔ ¬t ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (t b m : Prop) (h : ¬m) :
    test «shimon-bar-yochai» (¬t) (¬b) m ∧ test «shimon-bar-yochai» True False m := by
  simp [test] at * <;> grind

end Talmud.NightMourningException
