import VerifiedTalmud.Catalog
/-! 14:3:2. Index the three illustrations in 14:3–5 by the hearing status of the deceased brother and the daughter in the cited teaching. Leave the combination absent from those illustrations open. Record ḥalitza and levirate marriage in that order. The comparison concerns the two duties alone. The family relationships in the two cases differ. -/
namespace Talmud.TheHearingDaughtersCoWife
open Catalog

def words : List String := ["הלכה:", "שְׁנֵי", "אַחִין", "חֵרְשִׁין", "כול׳.", "צָרָתָהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בִּתּוֹ", "פִיקַּחַת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]
def context14s3p1 : List String := ["משנה:", "שְׁנֵי", "אַחִים", "חֵרְשִׁים", "נְשׂוּאִים", "לִשְׁתֵּי", "אֲחָיוֹת", "חֵרְשׁוֹת", "אוֹ", "לִשְׁתֵּי", "אֲחָיוֹת", "פִּקְחוֹת", "אוֹ", "לִשְׁתֵּי", "אֲחָיוֹת", "אַחַת", "חֵרֶשֶׁת", "וְאַחַת", "פִּיקַּחַת", "אוֹ", "שְׁתֵּי", "אֲחָיוֹת", "חֵרְשׁוֹת", "נְשׂוּאוֹת", "לִשְׁנֵי", "אַחִין", "פִּיקְחִין", "לִשְׁנֵי", "אַחִין", "חֵרְשִׁין", "לִשְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "וְאֶחָד", "פִּיקֵּחַ.", "הֲרֵי", "אֵילּוּ", "פְטוּרִין", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם.", "וְאִם", "הָיוּ", "נָכְרִיּוֹת", "יִכְנוֹסוּ", "וְאִם", "רָצוּ", "לְהוֹצִיא", "יוֹצִיאוּ.", "שְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "וְאֶחָד", "פִּיקֵּחַ", "נְשׂוּאִין", "לִשְׁתֵּי", "אֲחָיוֹת", "פִּקְחוֹת", "מֵת", "חֵרֵשׁ", "בַּעַל", "הַפִּיקַּחַת", "מַה", "יַעֲשֶׂה", "פִּיקֵּחַ", "בַּעַל", "הַפִּקַּחַת", "תֵּצֵא", "מִשּׁוּם", "אֲחוֹת", "אִשָּׁה.", "מֵת", "פִּקֵּחַ", "בַּעַל", "הַפִּקַּחַת", "מַה", "יַעֲשֶׂה", "חֵרֵשׁ", "בַּעַל", "הַפִּקַּחַת", "מוֹצִיא", "אִשְׁתּוֹ", "בְגְט", "וְאֶשֶׁת", "אָחִיו", "אֲסוּרָה", "לְעוֹלָם."]


inductive Ruling where
  | exempt | releaseOnly
  deriving DecidableEq
def coWife (brotherHearing daughterHearing : Bool) : Option Ruling :=
  if !brotherHearing then some .exempt
  else if !daughterHearing then some .releaseOnly
  else none
def duties (r : Ruling) := (decide (r = .releaseOnly),false)

theorem hearingDaughter (b : Bool) :
    ((words.drop 10).take 11 = ["בִּתּוֹ", "פִיקַּחַת", "נְשׂוּאָה", "לְאָחִיו", "חֵרֵשׁ.", "צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]) ∧
    (coWife b true = some .exempt ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem sameTwoExemptions :
    ((context14s3p1.drop 1).take 7 = ["שְׁנֵי", "אַחִים", "חֵרְשִׁים", "נְשׂוּאִים", "לִשְׁתֵּי", "אֲחָיוֹת", "חֵרְשׁוֹת"] ∧
     (context14s3p1.drop 36).take 7 = ["הֲרֵי", "אֵילּוּ", "פְטוּרִין", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."] ∧
     (words.drop 5).take 2 = ["צָרָתָהּ", "מָהוּ."] ∧
     (words.drop 15).take 6 = ["צָרָתָהּ", "פְטוּרָה", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם."]) ∧
    ((coWife false true).map duties = some (false,false) ∧ (coWife false true).map duties ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHearingDaughtersCoWife
