import VerifiedTalmud.Catalog
/-! 8:8:1. The first flag marks a deep mourner, the second the Pesaḥ. He eats the Pesaḥ but no other sancta. The first flag selects the House of Hillel (false: the House of Shammai), the second conversion on the eve. The Houses are schools, not catalog persons. -/
namespace Talmud.MournerAndConvertAtThePesach
open Catalog

def words : List String := ["משנה:", "אוֹנֵן", "טוֹבֵל", "וְאוֹכֵל", "פִּסְחוֹ", "לָעֶרֶב", "אֲבָל", "לֹא", "בַקֳּדָשִׁים.", "הַשּׁוֹמֵעַ", "עַל", "מֵתוֹ", "וּמִי", "שֶׁנִּתְלַקְּטוֹ", "לוֹ", "עֲצָמוֹת", "טוֹבֵל", "וְאוֹכֵל", "בַּקֳּדָשִׁים.", "גֵּר", "שֶׁנִּתְגַּיֵיר", "עֶרֶב", "פֶּסַח.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "טוֹבֵל", "וְאוֹכֵל", "אֶת", "פִּסְחוֹ", "לָעֶרֶב.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "הַפּוֹרֵשׁ", "מִן", "הָעָרְלָה", "כְּפוֹרֵשׁ", "מִן", "הַקֶּבֶר:"]

abbrev mayEat (deepMourner isPesach : Bool) := !deepMourner || isPesach
abbrev convertEats (hillelView convertedOnEve : Bool) := !(hillelView && convertedOnEve)

theorem textualCase (p : Bool) :
    ((words.drop 1).take 8 = ["אוֹנֵן", "טוֹבֵל", "וְאוֹכֵל", "פִּסְחוֹ", "לָעֶרֶב", "אֲבָל", "לֹא", "בַקֳּדָשִׁים."]) ∧
    (mayEat true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    ((words.drop 31).take 9 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "הַפּוֹרֵשׁ", "מִן", "הָעָרְלָה", "כְּפוֹרֵשׁ", "מִן", "הַקֶּבֶר:"]) ∧
    (convertEats h true = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MournerAndConvertAtThePesach
