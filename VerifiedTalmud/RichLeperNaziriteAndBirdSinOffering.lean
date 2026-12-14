import VerifiedTalmud.Catalog
/-! 8:2:5–6. The first flag marks wealth, the second that he wrote his property over to another; a rich man’s poor offering does not count, so he must first give away his property. The days of his leprosy do not count toward his nazirite term. -/
namespace Talmud.RichLeperNaziriteAndBirdSinOffering
open Catalog

def paragraph5 : List String := ["הָבִיא", "חַטָּאת", "בְּהֵמָה", "אֵינוֹ", "יָכוֹל", "שֶׁאֵין", "לוֹ", "חַטָּאת", "בְּהֵמָה.", "חַטָּאת", "הָעוֹף", "אֵינוֹ", "יָכוֹל", "שֶׁהֲרֵי", "עָשִׁיר", "שֶׁהֵבִיא", "קָרְבָּן", "עָנִי", "לֹא", "יָצָא.", "כֵּיצַד", "יַעֲשֶׂה.", "יִכְתּוֹב", "נְכָסָיו", "לְאַחֵר", "וְיָבִיא", "קָרְבָּן", "עָנִי.", "נִמְצָא", "עָשִׁיר", "מֵבִיא", "חַטָּאת", "עוֹף.", "וּמַתְנֶה", "עָלֶיהָ", "וְאוֹמֵר.", "אִם", "טָמֵא", "הָיִיתִי", "הֲרֵי", "זֶה", "חוֹבָתִי.", "וְאִם", "לָאו", "הֲרֵי", "הוּא", "סָפֵק."]
def paragraph6 : List String := ["אוֹכֵל", "בַּקֳּדָשִׁים", "מִיָּד.", "לִשְׁתּוֹת", "יַיִן", "וְלִיטַּמֵּא", "לַמֵּתִים", "אֵינוֹ", "יָכוֹל.", "שֶׁאֵין", "נְזִירוּתוֹ", "עוֹלָה", "לוֹ", "מִתּוֹךְ", "צָרְעָתוֹ."]

def words : List String := paragraph5 ++ paragraph6
abbrev birdSinValid (wealthy gaveAway : Bool) : Bool := !wealthy || gaveAway
abbrev dayCounts (leprous naziriteDay : Bool) : Bool := naziriteDay && !leprous

theorem textualCase  :
    ((words.drop 13).take 6 = ["שֶׁהֲרֵי", "עָשִׁיר", "שֶׁהֵבִיא", "קָרְבָּן", "עָנִי", "לֹא"]) ∧
    (birdSinValid true false = false ∧ birdSinValid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 56).take 5 = ["שֶׁאֵין", "נְזִירוּתוֹ", "עוֹלָה", "לוֹ", "מִתּוֹךְ"]) ∧
    (dayCounts true true = false ∧ dayCounts false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RichLeperNaziriteAndBirdSinOffering
