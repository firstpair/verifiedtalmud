import VerifiedTalmud.Catalog
/-! 1:2:1. Hold the duty of care fixed. The rule treats a qualifying partial ground as sufficient even without a full ground. It does not compute a damages amount. In the stated comparison shared use removes the exclusive-premises exception. The other two property requirements still apply. -/
namespace Talmud.PartialResponsibilityAndTheSharedPremises
open Catalog

def words : List String := ["משנה:", "כָּל", "שֶׁחַבְתִּי", "בִשְׁמִירָתוֹ", "הִכְשַׁרְתִּי", "אֶת", "נִזְקוֹ.", "הִכְשַׁרְתִּי", "בְּמִקְצָת", "נִזְקוֹ", "חַבְתִּי", "בְתַשְׁלוּמֵי", "נִזְקוֹ", "כְּהֶכְשֵׁר", "כָּל", "נִזְקוֹ.", "נְכָסִים", "שֶׁל", "בְּנֵי", "בְרִית", "וּנְכָסִים", "הַמְיוּחָדִים", "חוּץ", "מֵרְשׁוּת", "הַמְיוּחֶדֶת", "לַמַּזִּיק", "וּרְשׁוּת", "הַנִּיזָּק", "וְהַמַּזִּיק", "בְּתַשְׁלוּמִים."]

abbrev scope1001 (covenant privateProperty exclusive : Bool) := covenant && privateProperty && !exclusive
abbrev ground1001 (partly fullGround : Bool) := partly || fullGround

theorem textualCase (f : Bool) :
    ((words.drop 7).take 9 = ["הִכְשַׁרְתִּי", "בְּמִקְצָת", "נִזְקוֹ", "חַבְתִּי", "בְתַשְׁלוּמֵי", "נִזְקוֹ", "כְּהֶכְשֵׁר", "כָּל", "נִזְקוֹ."]) ∧
    (ground1001 true f = ground1001 f true ∧ ground1001 true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c p : Bool) :
    ((words.drop 22).take 8 = ["חוּץ", "מֵרְשׁוּת", "הַמְיוּחֶדֶת", "לַמַּזִּיק", "וּרְשׁוּת", "הַנִּיזָּק", "וְהַמַּזִּיק", "בְּתַשְׁלוּמִים."]) ∧
    (scope1001 c p false ≠ scope1001 c p true ↔ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.PartialResponsibilityAndTheSharedPremises
