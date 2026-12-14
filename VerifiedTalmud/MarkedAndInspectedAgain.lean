import VerifiedTalmud.Catalog
/-! 1:1:11–13. A flood of rain may have washed the marks away. In a late year the plants were not yet recognizable in Adar. -/
namespace Talmud.MarkedAndInspectedAgain
open Catalog

def paragraph11 : List String := ["מְתַקְּנִין", "אֶת", "הַדְּרָכִים", "וְאֶת", "הָרְחוֹבוֹת", "וְאֶת", "מִקְווֹת", "הַמַּיִם", "וְעוֹשִׂין", "כָּל", "צוֹרְכֵי", "הָרַבִּים.", "אֵילּוּ", "הֵן", "צוֹרְכֵי", "הָרַבִּים.", "דָּנִין", "דִּינֵי", "מָמוֹנוֹת", "וְדִינֵי", "נְפָשׁוֹת", "דִּינֵי", "מַכּוֹת", "וּפוֹדִין", "עֲרָכִין", "וַחֲרָמִין", "וְהֶקְדֵּישׁוֹת", "וּמַשְׁקִין", "אֵת", "הַסּוֹטָה", "וְשׂוֹרְפִין", "אֶת", "הַפָּרָה", "וְעוֹרְפִין", "עֶגְלָה", "עֲרוּפָה", "וְרוֹצְעִין", "עֶבֶד", "עִבְרִי", "וּמְטָהֲרִין", "אֵת", "הַמְּצוֹרָע", "וּמְפָרְקִין", "אֶת", "הַמִּנְעָל", "מֵעַל", "גַּבֵּי", "הָאֵימוּם", "וְאֵין", "מַחֲזִירִין", "אוֹתוֹ."]
def paragraph12 : List String := ["וּמְצַיְּינִין", "עַל", "הַקְּבָרוֹת.", "לֹא", "כְבָר", "צִיְינוּ", "מֵאֲדָר.", "תִּיפְתָּר", "שֶׁיָּרַד", "שֶׁטֶף", "שֶׁלְגְּשָׁמִים", "וּשְׁטָפוֹ."]
def paragraph13 : List String := ["וְיוֹצְאִין", "אַף", "עַל", "הַכִּלְאָיִם.", "לֹא", "כְבָר", "יָצְאוּ", "בַּאֲדָר.", "תִּיפְתָּר", "שֶׁהָיְתָה", "הַשָּׁנָה", "אֲפֵילָה", "וְאֵין", "הַצְּמָחִין", "נִיכָּרִין."]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev markAgain (markedInAdar washedAway : Bool) := !markedInAdar || washedAway
abbrev inspectAgain (wentOutInAdar plantsRecognizable : Bool) := !wentOutInAdar || !plantsRecognizable

theorem textualCase (w : Bool) :
    ((words.drop 54).take 3 = ["לֹא", "כְבָר", "צִיְינוּ"] ∧
     (words.drop 58).take 4 = ["תִּיפְתָּר", "שֶׁיָּרַד", "שֶׁטֶף", "שֶׁלְגְּשָׁמִים"]) ∧
    (markAgain true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 67).take 3 = ["לֹא", "כְבָר", "יָצְאוּ"] ∧
     (words.drop 71).take 6 = ["תִּיפְתָּר", "שֶׁהָיְתָה", "הַשָּׁנָה", "אֲפֵילָה", "וְאֵין", "הַצְּמָחִין"]) ∧
    (inspectAgain true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MarkedAndInspectedAgain
