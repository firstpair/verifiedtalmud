import VerifiedTalmud.Catalog
/-! 69b:11. Distinguish custody of the impulse to idolatry from custody of the sexual impulse. Fixing the first component leaves the second free, which explains the additional petition. Record acquisition of custody while preserving the earlier state. The account does not yet report destruction of the impulse. -/
namespace Talmud.TheSecondPetitionAtTheFavorableHour
open Catalog

def words : List String := ["אמרו", "הואיל", "ועת", "רצון", "הוא", "נבעי", "רחמי", "איצרא", "דעבירה", "בעו", "רחמי", "ואמסר", "בידייהו"]

abbrev custody969 (first second : Bool) := (first,second)

theorem textualCase (s : Bool) :
    ((words.drop 0).take 9 = ["אמרו", "הואיל", "ועת", "רצון", "הוא", "נבעי", "רחמי", "איצרא", "דעבירה"]) ∧
    ((custody969 true s).1 = true ∧ (custody969 true s = custody969 true true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 9).take 4 = ["בעו", "רחמי", "ואמסר", "בידייהו"]) ∧
    (custody969 f false ≠ custody969 f true ∧ (custody969 f false).1 = (custody969 f true).1) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheSecondPetitionAtTheFavorableHour
