import VerifiedTalmud.Catalog
/-! 5:1:16. The first flag marks the desert, the second the Ark. The catalog’s rav-aha covers the Jerusalem Talmud’s Rebbi Aḥa. The Ark set the directions, carried by the Kohathites. -/
namespace Talmud.TheArkSetTheDirections
open Catalog

def words : List String := ["וּבַמִּדְבָּר", "מִי", "הָיָה", "מְכַוֵּין", "לָהֶן", "אֶת", "הָרוּחוֹת.", "אָמַר", "רִבִּי", "אָחָא.", "אָרוֹן", "הָיָה", "מְכַוֵּין", "לָהֶם", "אֶת", "הָרוּחוֹת.", "הָדָא", "הוּא", "דִכְתִיב", "וְנָסְעוּ", "הַקְּהָתִים", "נוֹשְׂאֵי", "הַמִּקְדָּשׁ.", "זֶה", "הָאָרוֹן.", "וְהֵקִימוּ", "בְּנֵי", "מְרָרִי.", "אֶת", "הַמִּשְׁכָּן", "עַד", "בּוֹאָם.", "בְּנֵי", "קְהָת", "שֶׁעֲלֵיהֶן", "הָיָה", "הָאָרוֹן", "נָתוּן."]

abbrev setsDirections (inDesert isArk : Bool) : Bool := inDesert && isArk

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 8).take 2 = ["רִבִּי", "אָחָא."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 0).take 6 = ["וּבַמִּדְבָּר", "מִי", "הָיָה", "מְכַוֵּין", "לָהֶן", "אֶת"]) ∧
    (setsDirections true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 10).take 5 = ["אָרוֹן", "הָיָה", "מְכַוֵּין", "לָהֶם", "אֶת"]) ∧
    (setsDirections true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheArkSetTheDirections
