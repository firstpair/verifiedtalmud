import VerifiedTalmud.Catalog
/-! 20a:6–7. The first field allows ḥalitza and the second allows marriage. A forbidden relation removes both options while either lesser prohibition leaves only ḥalitza. Where the first sister never entered the bond and the other has no independent prohibition, both alternatives remain. -/
namespace Talmud.ThreeOutcomesOfTheLevirateBond
open Catalog

def paragraph6 : List String := ["מתני׳", "כלל", "אמרו", "ביבמה", "כל", "שהיא", "איסור", "ערוה", "לא", "חולצת", "ולא", "מתייבמת", "איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת"]
def paragraph7 : List String := ["אחותה", "שהיא", "יבמתה", "חולצת", "או", "מתייבמת"]

def words : List String := paragraph6 ++ paragraph7
abbrev options155 (relative lesser : Bool) := (!relative, !relative && !lesser)

theorem textualCase (r : Bool) :
    ((words.drop 6).take 6 = ["איסור", "ערוה", "לא", "חולצת", "ולא", "מתייבמת"] ∧
     (words.drop 12).take 7 = ["איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת"]) ∧
    (options155 r true = (!r,false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 19).take 6 = ["אחותה", "שהיא", "יבמתה", "חולצת", "או", "מתייבמת"]) ∧
    (options155 false false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOutcomesOfTheLevirateBond
