import VerifiedTalmud.Catalog
/-! 2:1:4–5. The first flag marks dedications to the altar and the second the word “redeemed”. Every term serves for exchange except redemption, so “this is redeemed for that” is no exchange. Rebbi Hoshaia, who adds a baraita, is taken as Rabbi Oshaya, the catalog’s entry for both spellings. The first flag marks the word valuation and the second the word worth. “His valuation is on me” pays the valuation; the term worth never serves for valuation. -/
namespace Talmud.ExchangeAndValuationWords
open Catalog

def paragraph4 : List String := ["כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "חִילּוּל", "חוּץ", "מִלְּשׁוֹן", "תְּמוּרָה.", "כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "תְּמוּרָה", "חוּץ", "מִלְּשׁוֹן", "חִילּוּל.", "אָמַר", "לְקָדְשֵׁי", "מִזְבֵּחַ.", "הֲרֵי", "זֶה", "תַּחַת", "זֶה.", "תְּמוּרַת", "זוֹ.", "חֲלִיפֵי", "זוֹ.", "הֲרֵי", "זוֹ", "תְּמוּרָה.", "זוֹ", "מְחוּלֶּלֶת", "עַל", "זוֹ.", "אֵינָהּ", "תְּמוּרָה.", "אָמַר", "לְקָדְשֵׁי", "בֶּדֶק", "הַבַּיִת.", "הֲרֵי", "זוֹ", "תַּחַת", "זוֹ.", "חֲלִיפֵי", "זוֹ.", "נִתְפְּשָׂה", "בְדָמִים.", "תְּמוּרַת", "זוֹ.", "לֹא", "נִתְפְּסָה", "בְדָמִים.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "חֲלִיפֵּי", "זוֹ.", "תְּמוּרַת", "זוֹ.", "לֹא", "אָמַר", "כְּלוּם.", "אָהֵן", "מְשַׁמֵּשׁ", "לְשׁוֹן", "חִילּוּל", "וּלְשׁוֹן", "תְּמוּרָה.", "אִילֵּין", "קָדְשֵׁי", "מִזְבֵּחַ", "אִית", "בָּהוּ", "חִילּוּל", "וְאִית", "בָּהוּ", "תְּמוּרָה.", "קָדְשֵׁי", "בֶּדֶק", "הַבַּיִת", "שֶׁקָּדַם", "הֶקְדֵּישָׁן", "אֶת", "מוּמָן", "הֲרֵי", "זוֹ", "תַּחַת", "זוֹ.", "בָּא", "לְהַקְרִיב", "תְּמִימָה", "אוֹמְרִים", "לוֹ.", "לְדָמִים", "קָדְשָׁה.", "בָּא", "לוֹכַל", "בַּעַל", "מוּם", "אוֹמְרִים", "לוֹ.", "לִתְמוּרָה", "קָדְשָׁה.", "וְהָיָה", "הוּא", "וּתְמוּרָתוֹ", "יִהְיֶה", "קוֹדֶשׁ.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "לָעְזָר.", "מִכֵּיוָן", "שֶהוּא", "יוֹדֵעַ", "שֶׁכָּל", "הַמֵּימַר", "לוֹקֶה", "אַף", "הוּא", "לֹא", "עָלַת", "עַל", "דַּעְתּוֹ", "לְהָמִיר."]
def paragraph5 : List String := ["כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "עֲרָכִין", "חוּץ", "מִלְּשׁוֹן", "דָּמִים.", "כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "דָּמִים", "חוּץ", "מִלְּשׁוֹן", "עֲרָכִין.", "אָמַר", "לְאָדָם.", "עִילּוּיִין", "עָלַי.", "סִידּוּרוֹ", "עָלַי.", "שׁוּמוֹ", "עָלַי.", "עֶרְכּוֹ", "עָלַי.", "נוֹתֵן", "אֶת", "עֶרְכּוֹ.", "דָּמָיו", "עָלַי.", "נוֹתֵן", "אֶת", "דָּמָיו.", "אָהֵן", "שׁוּם", "מְשַׁמֵּשׁ", "לְשׁוֹן", "עֲרָכִים", "וּלְשׁוֹן", "דָּמִים.", "אָהֵן", "אָדָם", "אִית", "בֵּיהּ", "עֲרָכִים", "וְאִית", "בֵּיהּ", "דָּמִים.", "אָמַר", "לְאָדָם.", "שׁוּמוֹ", "עָלַי.", "אִם", "הָיָה", "נָאֶה", "נוֹתֵן", "אֶת", "דָּמָיו.", "אִם", "הָיָה", "כָאוּר", "נוֹתֵן", "אֶת", "עֶרְכּוֹ."]

def words : List String := paragraph4 ++ paragraph5
abbrev isExchange (altarDedication saidRedeemed : Bool) := altarDedication && !saidRedeemed
abbrev paysValuation (saidValuation saidWorth : Bool) := saidValuation && !saidWorth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 54).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 30).take 6 = ["זוֹ", "מְחוּלֶּלֶת", "עַל", "זוֹ.", "אֵינָהּ", "תְּמוּרָה."]) ∧
    (isExchange true false = true ∧ isExchange a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 151).take 5 = ["עֶרְכּוֹ", "עָלַי.", "נוֹתֵן", "אֶת", "עֶרְכּוֹ."]) ∧
    (paysValuation true false = true ∧ paysValuation v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ExchangeAndValuationWords
