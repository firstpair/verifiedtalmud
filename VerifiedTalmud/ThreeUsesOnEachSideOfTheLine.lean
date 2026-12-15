import VerifiedTalmud.Catalog
/-! 63a:18–19. Fix validity elsewhere as stated for this bird offering. At a corner false denotes north or east respectively. Count the two libations plus the bird burnt offering when the east is overcrowded. Count eligible rites, not actual occurrences. -/
namespace Talmud.ThreeUsesOnEachSideOfTheLine
open Catalog

def paragraph18 : List String := ["מתני׳", "חטאת", "העוף", "היתה", "נעשית", "על", "קרן", "דרומית", "מערבית", "ובכל", "מקום", "היתה", "כשירה", "אלא", "זה", "היתה", "מקומה", "ושלשה", "דברים", "היתה", "אותה", "קרן", "משמשת", "מלמטה", "ושלשה", "מלמעלה", "מלמטה", "חטאת", "העוף", "והגשות", "ושירי", "הדם"]
def paragraph19 : List String := ["ומלמעלן", "ניסוך", "היין", "והמים", "ועולת", "העוף", "כשהיא", "רבה", "במזרח"]

def words : List String := paragraph18 ++ paragraph19
abbrev usual (south west : Bool) := south && west
abbrev upperCount (overflow : Bool) : Nat := 2 + if overflow then 1 else 0

theorem textualCase (s w : Bool) :
    ((words.drop 5).take 12 = ["על", "קרן", "דרומית", "מערבית", "ובכל", "מקום", "היתה", "כשירה", "אלא", "זה", "היתה", "מקומה"]) ∧
    (usual s w = false ↔ s = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (o : Bool) :
    ((words.drop 17).take 9 = ["ושלשה", "דברים", "היתה", "אותה", "קרן", "משמשת", "מלמטה", "ושלשה", "מלמעלה"] ∧
     (words.drop 33).take 8 = ["ניסוך", "היין", "והמים", "ועולת", "העוף", "כשהיא", "רבה", "במזרח"]) ∧
    (upperCount o = 3 ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThreeUsesOnEachSideOfTheLine
