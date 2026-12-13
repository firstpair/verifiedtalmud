import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 103a:17. The exclusion in Rabbi Yose son of Rabbi Yehuda’s teaching is narrowed to a deceased convert without heirs.
MODEL: Track the stated exception only, contrasting it with exclusion by status alone.
-/
namespace Talmud.HeirlessConvertException
open Catalog

def test (v : Person) (c d h : Prop) := v=«rabbi-yose-b-yehudah» ∧ (c ∧ d ∧ ¬h)

theorem criterion (c d h : Prop) :
    c ∧ ¬test «rabbi-yose-b-yehudah» c d h ↔ c ∧ (¬d ∨ h) := by
  simp [test] at * <;> grind

theorem boundary (c h : Prop) :
    (test «rabbi-yose-b-yehudah» c False h ↔ test «rabbi-yose-b-yehudah» c True h) ↔ (c → h) := by
  simp [test] at * <;> grind

end Talmud.HeirlessConvertException
