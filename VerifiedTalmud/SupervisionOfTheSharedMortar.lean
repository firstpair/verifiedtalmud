import VerifiedTalmud.Catalog
/-! 144a:1. Consider the objection about personal labor. If oversight is the only task, it distinguishes the adult only when the younger heirs cannot perform it. The answer assumes the younger heirs can supervise and no additional skill is required. This removes the proposed ground for unequal shares. -/
namespace Talmud.SupervisionOfTheSharedMortar
open Catalog

def words : List String := ["אודייני", "השכר", "לאמצע", "והא", "אודייני", "דמחמת", "עצמו", "[הוא]", "שאני", "אודייני", "דלנטירותא", "הוא", "דעבידא", "ואפילו", "קטנים", "נמי", "מצו", "מנטרי", "לה:"]

abbrev special491 (supervision extraSkill : Bool) (minorCan : Bool) := extraSkill || (supervision && !minorCan)

theorem textualCase (m : Bool) :
    ((words.drop 0).take 3 = ["אודייני", "השכר", "לאמצע"] ∧
     (words.drop 3).take 5 = ["והא", "אודייני", "דמחמת", "עצמו", "[הוא]"]) ∧
    (special491 true false m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    ((words.drop 8).take 11 = ["שאני", "אודייני", "דלנטירותא", "הוא", "דעבידא", "ואפילו", "קטנים", "נמי", "מצו", "מנטרי", "לה:"]) ∧
    (special491 s false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SupervisionOfTheSharedMortar
