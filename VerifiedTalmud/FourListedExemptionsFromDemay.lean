import VerifiedTalmud.Catalog
/-! 2:7:4. The flags stand for the four specified descriptions in order. Test only the quoted demay exemption. Model a disjunction without assuming disjoint categories. Failure to meet the list leaves possible exemptions elsewhere open. -/
namespace Talmud.FourListedExemptionsFromDemay
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "חַלַּת", "עַם", "הָאָרֶץ", "וְהַמְּדוּמָע", "וְהַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "וּשְׁיֵרֵי", "מְנָחוֹת", "פְּטוּרִין", "מִן", "הַדְּמַאי."]

abbrev listed1084 (hallah mixture purchased remnants : Bool) := hallah || mixture || purchased || remnants

theorem textualCase (h m r : Bool) :
    ((words.drop 2).take 12 = ["חַלַּת", "עַם", "הָאָרֶץ", "וְהַמְּדוּמָע", "וְהַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "וּשְׁיֵרֵי", "מְנָחוֹת", "פְּטוּרִין", "מִן", "הַדְּמַאי."]) ∧
    (listed1084 h m true r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> cases r <;> decide

theorem consequence (h m p : Bool) :
    ((words.drop 2).take 12 = ["חַלַּת", "עַם", "הָאָרֶץ", "וְהַמְּדוּמָע", "וְהַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "וּשְׁיֵרֵי", "מְנָחוֹת", "פְּטוּרִין", "מִן", "הַדְּמַאי."]) ∧
    (listed1084 h m p true ≠ listed1084 h m p false ↔ h = false ∧ m = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> cases p <;> decide

end Talmud.FourListedExemptionsFromDemay
