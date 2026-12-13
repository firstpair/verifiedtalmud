import VerifiedTalmud.Catalog
/-! 2:7:9. Appending the expression about hearing to Rabbi Ḥama bar Ukva’s list increases its length from five to six without duplicating a listed expression. If each expression can independently attach to the preceding or following clause, adding Rabbi Tanḥuma’s example doubles the possible joint choices from 32 to 64. -/
namespace Talmud.FiveHingesOfTheTorah
open Catalog

def words : List String := ["רִבִּי", "חוֹנִיָיה", "אָמַר.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "מַקְשֵׁי.", "אִם", "לְהַפְלִיגוֹ", "בִדְבָרִים", "הָיָה", "מְבַקֵּשׁ", "הָיָה", "לוֹ", "לְהַשִּׂיאוֹ", "בֶּחָמֵשׁ", "הַשִּׂאוֹת", "שֶׁבַּתּוֹרָה.", "וְאֵילּוּ", "הֵן.", "שְׁאֵת.", "אָרוּר.", "מָחָר.", "מְשׁוּקָּדִים.", "וְקָם.", "הֲלֹא", "אִם", "תֵּיטִיב", "שְׂאֵת", "אוֹ", "שְׂאֵת", "אִם", "לֹא", "תֵיטִיב.", "כִּי", "בְאַפָּם", "הָרְגוּ", "אִישׁ", "וּבִרְצֹנָם", "עִקְּרוּ", "שׁוֹר", "אָרוּר", "אוֹ", "אָרוּר", "אַפָּם", "כִּי", "עָז.", "וַיֹּאמֶר", "מֹשֶׁה", "אֶל", "יְהוֹשֻׁעַ", "צֵא", "הִלָּחֵם", "בַּעֲמָלֵק", "מָחָר", "אוֹ", "מָחר", "אָנֹכִי", "נִצָּב", "עַל", "רֹאשׁ", "הַגִּבְעָה.", "וּבַמְּנוֹרָה", "אַרְבָּעָה", "גְבִיעִים", "מְשׁוּקָּדִים", "או", "מְשׁוּקָּדִים", "כַּפְתֹּרֶיהָ", "וּפְרָחֶ‍יהָ.", "וַיֹּאמֶר", "יְי", "אֶל", "מֹשֶׁה", "הִנְּךָ", "שֹׁכֵב", "עִם", "אֲבֹתֶיךָ", "וְקָם", "אוֹ", "וְקָם", "הָעָם", "הַזֶּה", "וְזָנָה.", "רִבִּי", "תַּנְחוּמָא", "מוֹסִיף", "הָדָא.", "וּבְנֵי", "יַעֲקֹב", "בָּאוּ", "מִן", "הַשָּׂדֶה", "כְּשָׁמְעָם", "אוֹ", "כְּשָׁמְעָם", "וַיִּתְעַצְּבוּ", "הָאֲנָשִׁים.", "אָמַר", "רִבִּי", "לָא.", "יֵשׁ", "דְּבָרִים", "שֶׁמַּשִּׁיקִין", "עֲלֵיהֶן", "אֶת", "הַפֶּה.", "הֵיכְמַה", "דְאַתְּ", "אָמַר", "יִשָּׁקֵינִי", "מִנְּשִׁיקוֹת", "פִּיהוּ.", "אָמַר", "רִבִּי", "יִצְחָק.", "כָּתוּב", "וְאוֹתִי", "צִוָּה", "יְי.", "אוֹתִי", "וְאוֹתִי.", "נֶאֶמְרוּ", "לִי", "דְבָרִים", "שֶׁנֶּאֶמְרוּ", "לָכֶם.", "וְנֶאֶמְרוּ", "לִי", "דְבָרִים", "שֶׁנֶּאֶמְרוּ", "בֵינִי", "לְבֵין", "עַצְמִי."]

def terms := ["שאת.","ארור.","מחר.","משוקדים.","וקם."]
def extended := terms ++ ["כשמעם"]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 3).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 85).take 2 = ["רִבִּי", "תַּנְחוּמָא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 16).take 3 = ["בֶּחָמֵשׁ", "הַשִּׂאוֹת", "שֶׁבַּתּוֹרָה."] ∧
     (words.drop 21).take 5 = ["שְׁאֵת.", "אָרוּר.", "מָחָר.", "מְשׁוּקָּדִים.", "וְקָם."] ∧
     (words.drop 85).take 4 = ["רִבִּי", "תַּנְחוּמָא", "מוֹסִיף", "הָדָא."]) ∧
    (terms.length = 5 ∧ extended.length = 6 ∧ extended.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 55).take 5 = ["מָחָר", "אוֹ", "מָחר", "אָנֹכִי", "נִצָּב"] ∧
     (words.drop 94).take 5 = ["כְּשָׁמְעָם", "אוֹ", "כְּשָׁמְעָם", "וַיִּתְעַצְּבוּ", "הָאֲנָשִׁים."]) ∧
    (2^terms.length = (32:Nat) ∧ 2^extended.length = 2 * (2^terms.length : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveHingesOfTheTorah
