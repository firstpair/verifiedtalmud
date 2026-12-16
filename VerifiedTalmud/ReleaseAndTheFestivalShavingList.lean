import VerifiedTalmud.Catalog
/-! 3:1:1. Released tracks authorization by a sage. For the other categories assume the complete stated circumstance, including actual return or exit where required. Take the inquiry to concern a vow. An inquiry without release does not satisfy the listed exception. -/
namespace Talmud.ReleaseAndTheFestivalShavingList
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "מְגַלְּחִין", "בַּמּוֹעֵד", "הַבָּא", "מִמְּדִינַת", "הַיָּם", "וּמִבֵּית", "הַשִּׁבְיָה", "וְהַיּוֹצֵא", "מִבֵּית", "הָאֲסוֹרִים", "וּמְנוּדֶּה", "שֶׁהִתִּירוּ", "לוֹ", "חֲכָמִים.", "וְכֵן", "מִי", "שֶׁנִּשְׁאַל", "לֶחָכָם", "וְהוּתַּר", "וְהַנָּזִיר", "וְהַמְּצוֹרָע", "מִטּוּמְאָתוֹ", "לְטַהֲרָתוֹ:"]

inductive Circumstance1125 where
  | overseas | captivity | prison | ban | vow | nazir | purification
  deriving DecidableEq
open Circumstance1125
def listed1125 (released : Bool) : Circumstance1125 → Bool
  | ban | vow => released
  | _ => true

theorem textualCase (c : Circumstance1125) :
    ((words.drop 1).take 15 = ["וְאֵילּוּ", "מְגַלְּחִין", "בַּמּוֹעֵד", "הַבָּא", "מִמְּדִינַת", "הַיָּם", "וּמִבֵּית", "הַשִּׁבְיָה", "וְהַיּוֹצֵא", "מִבֵּית", "הָאֲסוֹרִים", "וּמְנוּדֶּה", "שֶׁהִתִּירוּ", "לוֹ", "חֲכָמִים."] ∧
     (words.drop 16).take 9 = ["וְכֵן", "מִי", "שֶׁנִּשְׁאַל", "לֶחָכָם", "וְהוּתַּר", "וְהַנָּזִיר", "וְהַמְּצוֹרָע", "מִטּוּמְאָתוֹ", "לְטַהֲרָתוֹ:"]) ∧
    (listed1125 false c ≠ listed1125 true c ↔ c = ban ∨ c = vow) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    ((words.drop 12).take 9 = ["וּמְנוּדֶּה", "שֶׁהִתִּירוּ", "לוֹ", "חֲכָמִים.", "וְכֵן", "מִי", "שֶׁנִּשְׁאַל", "לֶחָכָם", "וְהוּתַּר"]) ∧
    (listed1125 r ban = listed1125 r vow ∧ (listed1125 r vow = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReleaseAndTheFestivalShavingList
