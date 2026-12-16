import VerifiedTalmud.Catalog
/-! 108a:13. This opening clause continues on 108b. Compare the quantity reading reported by Rav Yehuda in Shmuel’s name with the restrictive reading of Rabbi Yosei there. Both bar a large batch made in the ordinary way. Under the quantity reading the small quantity for immediate use escapes the bar. Under the alternative it matters whether oil first went into the salt or water. The disagreement below concerns that small amount. -/
namespace Talmud.TheOpeningRuleOnBrine
open Catalog

def words : List String := ["מתני׳", "אין", "עושין", "הילמי", "בשבת"]

abbrev barred869 (large insistOnOil oilFirst : Bool) := if insistOnOil then !oilFirst else large

theorem textualCase (insist : Bool) :
    ((words.drop 1).take 4 = ["אין", "עושין", "הילמי", "בשבת"]) ∧
    (barred869 true insist false = true) := by
  refine ⟨by decide, ?_⟩
  cases insist <;> decide

theorem consequence (oil : Bool) :
    ((words.drop 1).take 4 = ["אין", "עושין", "הילמי", "בשבת"]) ∧
    (barred869 false false oil ≠ barred869 false true oil ↔ oil = false) := by
  refine ⟨by decide, ?_⟩
  cases oil <;> decide

end Talmud.TheOpeningRuleOnBrine
