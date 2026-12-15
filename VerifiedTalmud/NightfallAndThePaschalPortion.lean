import VerifiedTalmud.Catalog
/-! 41b:7. Fix one olive-bulk. Record liability for partial roasting first and exclusion from further group eating for the roasted case second. Compare the timing of the two distinct consequences without inferring permission to eat by day. -/
namespace Talmud.NightfallAndThePaschalPortion
open Catalog

def words : List String := ["ת\"ר", "אכל", "כזית", "נא", "מבעוד", "יום", "פטור", "כזית", "נא", "משחשיכה", "חייב", "אכל", "כזית", "צלי", "מבעוד", "יום", "לא", "פסל", "עצמו", "מבני", "חבורה", "כזית", "צלי", "משחשיכה", "פסל", "עצמו", "מבני", "החבורה"]

abbrev effects (night partialRoast : Bool) := (night && partialRoast, night && !partialRoast)

theorem textualCase (n : Bool) :
    ((words.drop 1).take 10 = ["אכל", "כזית", "נא", "מבעוד", "יום", "פטור", "כזית", "נא", "משחשיכה", "חייב"]) ∧
    ((effects n true).1 = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n p : Bool) :
    ((words.drop 11).take 17 = ["אכל", "כזית", "צלי", "מבעוד", "יום", "לא", "פסל", "עצמו", "מבני", "חבורה", "כזית", "צלי", "משחשיכה", "פסל", "עצמו", "מבני", "החבורה"]) ∧
    ((effects n false).2 = (effects n true).1 ∧ effects false p = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

end Talmud.NightfallAndThePaschalPortion
