import VerifiedTalmud.Catalog
import VerifiedTalmud.TheHearingDaughtersCoWife
/-! 14:4:2. Use the same partial table for the three cited teachings. The flags refer to the brother and the daughter in the illustration. Compare just the two illustrations with opposite statuses. Both address the co-wife, and the duty of release alone distinguishes their outcomes. -/
namespace Talmud.TheHearingBrothersMarriage
open Catalog

def words : List String := ["הלכה:", "שְׁנֵי", "אַחִים", "פִּקְחִים", "כול׳.", "צָרָתָהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "פִּקֵּחַ.", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."]
def context14s3p2 : List String := ["הלכה:", "שְׁנֵי", "אַחִין", "חֵרְשִׁין", "כול׳.", "צָרָתָהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בִּתּוֹ", "פִיקַּחַת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]


open TheHearingDaughtersCoWife
def outcome (b d : Bool) := (coWife b d).map duties

theorem releaseRequired (b d : Bool) :
    ((words.drop 10).take 9 = ["בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "פִּקֵּחַ.", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."]) ∧
    (outcome b d = some (true,false) ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem reversal (b : Bool) :
    ((context14s3p2.drop 10).take 11 = ["בִּתּוֹ", "פִיקַּחַת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."] ∧
     (words.drop 10).take 9 = ["בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "פִּקֵּחַ.", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."]) ∧
    (outcome b (!b) = some (b,false) ∧ outcome b (!b) ≠ outcome (!b) b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheHearingBrothersMarriage
