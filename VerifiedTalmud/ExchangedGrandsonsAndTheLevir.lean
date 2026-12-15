import VerifiedTalmud.Catalog
/-! 11:4:1. The flags mark that the widow is surely the wife of a brother and that she may be the wife of a father’s brother. Levirate marriage needs the first without the doubt of the second; here the doubt remains, so only ḥalîṣah is allowed. The flags mark that the widow may be their brother’s wife and that she may be their nephew’s wife. Either way she is permitted to them, so the choice is open when one of the two holds. -/
namespace Talmud.ExchangedGrandsonsAndTheLevir
open Catalog

def words : List String := ["משנה:", "הָאִשָּׁה", "שֶּׁנִּתְעָרַב", "וַולְדָּהּ", "בִּוְולַד", "כַּלָּתָהּ.", "הַגְדִּילוּ", "הַתַּעֲרוֹבוֹת", "וְנָשְׂאוּ", "נָשִׁים", "וָמֵתוּ.", "בְּנֵי", "הַכַּלָּה", "חוֹלְצִין", "וְלֹא", "מְיַיבְּמִין", "שֶׁהוּא", "סְפֵק", "אֵשֶׁת", "אָחִיו", "סְפֵק", "אֵשֶׁת", "אֲחִי", "אָבִיו.", "וּבְנֵי", "הַזְּקֵינָה", "אוֹ", "חוֹלְצִין", "אוֹ", "מְיַיבְּמִין", "שֶׁהוּא", "אֵשֶׁת", "אָחִיו", "וְאֵשֶׁת", "בֶּן", "אָחִיו.", "מֵתוּ", "הַכְּשֵׁרִים", "בְּנֵי", "הַתַּעֲרוֹבוֹת", "לִבְנֵי", "הַזְּקֵינָה", "חוֹלְצִין", "וְלֹא", "מְיַיבְּמִין", "שֶׁהוּא", "וְאֵשֶׁת", "אָחִיו", "סְפֵק", "אֵשֶׁת", "אֲחִי", "אָבִיו.", "וּבְנֵי", "הַכַּלָּה", "אֶחָד", "חוֹלֵץ", "וְאֶחָד", "מְיַיבֵּם."]

abbrev mayTakeInLevirate (certainBrotherWife doubtfulUncleWife : Bool) : Bool := certainBrotherWife && !doubtfulUncleWife
abbrev elderSonsMayChoose (brotherWife nephewWife : Bool) : Bool := brotherWife || nephewWife

theorem textualCase (c d : Bool) :
    ((words.drop 11).take 5 = ["בְּנֵי", "הַכַּלָּה", "חוֹלְצִין", "וְלֹא", "מְיַיבְּמִין"]) ∧
    (mayTakeInLevirate c d = true ↔ c = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (b n : Bool) :
    ((words.drop 24).take 6 = ["וּבְנֵי", "הַזְּקֵינָה", "אוֹ", "חוֹלְצִין", "אוֹ", "מְיַיבְּמִין"]) ∧
    (elderSonsMayChoose b n = true ↔ b = true ∨ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

end Talmud.ExchangedGrandsonsAndTheLevir
