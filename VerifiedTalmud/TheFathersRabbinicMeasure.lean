import VerifiedTalmud.Catalog
/-! 20b:14. Fix a minor with rabbinic obligation and a father whose portion also obligates him only rabbinically. Use a two level comparison of obligation strength. The explanation gives no discharge by the minor of a Torah obligation. -/
namespace Talmud.TheFathersRabbinicMeasure
open Catalog

def words : List String := ["ולטעמיך", "קטן", "בר", "חיובא", "הוא", "אלא", "הכי", "במאי", "עסקינן", "כגון", "שאכל", "שיעורא", "דרבנן", "דאתי", "דרבנן", "ומפיק", "דרבנן:"]

abbrev canDischarge (speakerTorah eaterTorah : Bool) := speakerTorah || !eaterTorah

theorem textualCase  :
    ((words.drop 9).take 4 = ["כגון", "שאכל", "שיעורא", "דרבנן"]) ∧
    (canDischarge false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 13).take 4 = ["דאתי", "דרבנן", "ומפיק", "דרבנן:"]) ∧
    (canDischarge false t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheFathersRabbinicMeasure
