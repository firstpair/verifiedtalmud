import VerifiedTalmud.Catalog
/-! 11:5:1–2. Exactly one child has each status. Both the priest and a priest’s slave may eat teruma. Compare the two personal permissions with the single joint allocation. -/
namespace Talmud.OneGranaryPortionForTwoEligibleChildren
open Catalog

def paragraph1 : List String := ["משנה:", "כֹּהֶנֶת", "שֶׁנִּתְעָרַב", "וַולְדָּהּ", "בִּוְולַד", "שִׁפְחָתָהּ", "הֲרֵי", "אֵילּוּ", "אוֹכְלִין", "בַּתְּרוּמָה", "וְחוֹלְקִין", "חֶלֶק", "אֶחָד", "לַגּוֹרֶן", "וְאֵינָן", "מִטַּמְּאִין", "לַמֵּתִים", "וְאֵינָן", "נוֹשְׂאִין", "נָשִׁים", "בֵּין", "כְּשֵׁירוֹת", "בֵּין", "פְּסוּלוֹת."]
def paragraph2 : List String := ["הלכה:", "כֹּהֶנֶת", "שֶׁנִּתְעָרַב", "וַולְדָּהּ", "כול׳.", "הֲרֵי", "אֵילּוּ", "אוֹכְלִין", "בַּתְּרוּמָה.", "שֶׁכֵּן", "עַבְדֵי", "כֹהֲנִים", "אוֹכְלִין", "בַּתְּרוּמָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev eligibility (firstPriest : Bool) := ((firstPriest || !firstPriest),(!firstPriest || firstPriest))

theorem textualCase (p : Bool) :
    ((words.drop 1).take 9 = ["כֹּהֶנֶת", "שֶׁנִּתְעָרַב", "וַולְדָּהּ", "בִּוְולַד", "שִׁפְחָתָהּ", "הֲרֵי", "אֵילּוּ", "אוֹכְלִין", "בַּתְּרוּמָה"] ∧
     (words.drop 33).take 5 = ["שֶׁכֵּן", "עַבְדֵי", "כֹהֲנִים", "אוֹכְלִין", "בַּתְּרוּמָה."]) ∧
    (eligibility p = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 6).take 8 = ["הֲרֵי", "אֵילּוּ", "אוֹכְלִין", "בַּתְּרוּמָה", "וְחוֹלְקִין", "חֶלֶק", "אֶחָד", "לַגּוֹרֶן"]) ∧
    ((if (eligibility p).1 then 1 else 0) + (if (eligibility p).2 then 1 else 0) > 1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneGranaryPortionForTwoEligibleChildren
