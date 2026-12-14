import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 42a:11-12. Rabbi Shimon ben Yehuda reports Rabbi Shimon’s exclusion and the Gemara tests whether dropping one category would collapse the distinction.
MODEL: Track explicit exclusion of a tumtum and the rival treatment as sacred in doubt as jointly needed to distinguish the readings in the proposed comparison. The argument continues elsewhere.
-/
namespace Talmud.UncertainFirstbornReading
open Catalog

def test (v w : Person) (e t : Prop) := v=«rabbi-shimon-b-yehudah» ∧ w=«shimon-bar-yochai» ∧ (e ∧ t)

theorem criterion (e t : Prop) :
    ¬test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» e t ∧ test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» True t ↔ ¬e ∧ t := by
  simp [test,«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (e t : Prop) :
    (test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» e t ↔ test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» e (¬t)) ↔ ¬e := by
  simp [test,«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»] at * <;> grind

end Talmud.UncertainFirstbornReading
