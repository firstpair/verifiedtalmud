import VerifiedTalmud.Catalog
/-! 1:4:1. Count equal units used on the weaver’s fingers and on the carder’s wool. Keep the lots distinct. The count measures the oil subject to the rule before any tithe is calculated. Transfer k units while keeping total volume fixed. The only two destinations are the uses in the Mishnah. -/
namespace Talmud.WeaverAndCarderOil
open Catalog

def words : List String := ["משנה:", "הַדְּמַאי", "מְעָרְבִין", "בּוֹ", "וּמִשְתַּתְּפִין", "בּוֹ", "מְבָרְכִין", "עָלָיו", "וּמְזַמְּנִין", "עָלָיו", "וּמַפְרִישִׁין", "אוֹתוֹ", "עָרוּם", "בֵּין", "הַשְּׁמָשׁוֹת.", "וְאִם", "הִקְדִּים", "מַעֲשֵׂר", "שֵׁנִי", "לָרִאשׁוֹן", "אֵין", "בְּכָךְ", "כְּלוּם.", "שֶׁמֶן", "שֶהַגִּירְדִּי", "סָךְ", "בְּאֶצְבְּעוֹתָיו", "חַיָיב", "בִּדְמַאי.", "וְשֶׁהַסּוֹרֵק", "נוֹתֵן", "בַּצֶּמֶר", "פָּטוּר", "מִן", "הַדְּמַאי."]

abbrev subject1781 (hands wool : Nat) := (hands + wool) - wool

theorem textualCase (hands wool : Nat) :
    ((words.drop 23).take 12 = ["שֶׁמֶן", "שֶהַגִּירְדִּי", "סָךְ", "בְּאֶצְבְּעוֹתָיו", "חַיָיב", "בִּדְמַאי.", "וְשֶׁהַסּוֹרֵק", "נוֹתֵן", "בַּצֶּמֶר", "פָּטוּר", "מִן", "הַדְּמַאי."]) ∧
    (subject1781 hands wool = hands ∧ subject1781 0 wool = 0) := by
  refine ⟨by decide, ?_⟩
  unfold subject1781
  omega

theorem consequence (h k w : Nat) :
    ((words.drop 29).take 6 = ["וְשֶׁהַסּוֹרֵק", "נוֹתֵן", "בַּצֶּמֶר", "פָּטוּר", "מִן", "הַדְּמַאי."]) ∧
    (subject1781 (h+k) w = subject1781 h (w+k) + k) := by
  refine ⟨by decide, ?_⟩
  unfold subject1781
  omega

end Talmud.WeaverAndCarderOil
