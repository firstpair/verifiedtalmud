import VerifiedTalmud.Catalog
import VerifiedTalmud.TheHearingDaughtersCoWife
/-! 14:5:2. In the opening pair one brother is deaf and the other hearing. The illustration pairs the deaf brother with a deaf daughter. Compare the two ordered pairs with the deaf brother first. Allow the two hearing flags to vary across the three cases. The husband’s status singles out the exemptions. The daughter’s status cannot separate the second and third cases. -/
namespace Talmud.TheThirdCoWifeQuestion
open Catalog

def words : List String := ["הלכה:", "שְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "כול׳.", "צָרָתָהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]
def context14s5p1 : List String := ["משנה:", "שְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "וְאֶחָד", "פִּיקֵּחַ", "נְשׂוּאִין", "לִשְׁתֵּי", "אֲחָיוֹת", "אַחַת", "חֵרֶשֶׁת", "וְאַחַת", "פִּיקַּחַת", "מֵת", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "מַה", "יַעֲשֶׂה", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "תֵּצֵא", "מְשּׁוּם", "אֲחוֹת", "אִשָּׁה.", "מֵת", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "מַה", "יַעֲשֶׂה", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "מוֹצִיא", "אִשְׁתּוֹ", "בְגֵט", "וְאֶשֶׁת", "אָחִיו", "אֲסוּרָה", "לְעוֹלָם."]
def context14s3p2 : List String := ["הלכה:", "שְׁנֵי", "אַחִין", "חֵרְשִׁין", "כול׳.", "צָרָתָהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בִּתּוֹ", "פִיקַּחַת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]
def context14s4p2 : List String := ["הלכה:", "שְׁנֵי", "אַחִים", "פִּקְחִים", "כול׳.", "צָרָתָהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "פִּקֵּחַ.", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."]


open TheHearingDaughtersCoWife

theorem twoPairs :
    ((context14s5p1.drop 1).take 6 = ["שְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "וְאֶחָד", "פִּיקֵּחַ"] ∧
     (words.drop 1).take 5 = ["שְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "כול׳."] ∧
     (words.drop 11).take 5 = ["בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ."]) ∧
    ((false,true) ≠ (false,false) ∧ coWife false false = some .exempt) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whichStatusMatters (b d : Bool) :
    ((context14s3p2.drop 10).take 5 = ["בִּתּוֹ", "פִיקַּחַת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ."] ∧
     (context14s4p2.drop 10).take 5 = ["בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "פִּקֵּחַ."] ∧
     (words.drop 11).take 11 = ["בִּתּוֹ", "חֵרֶשֶׁת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]) ∧
    ((coWife b d = some .exempt ↔ b = false) ∧ coWife true false ≠ coWife false false ∧ (coWife b d = none ↔ b = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.TheThirdCoWifeQuestion
