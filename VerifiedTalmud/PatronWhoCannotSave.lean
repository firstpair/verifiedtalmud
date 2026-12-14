import VerifiedTalmud.Catalog
/-! 9:1:15. Rebbi Yudan in the name of Rebbi Isaac. The stages are arrest (1), trial (2) and being thrown into the water (3). A human patron helps at the first two but not at the third. He saved Jonah from inside the fish, even at the third stage. -/
namespace Talmud.PatronWhoCannotSave
open Catalog

def words : List String := ["רִבִּי", "יוּדָן", "בְּשֵׁם", "רִבִּי", "יִצְחָק", "שִׁיטָּה", "אוֹחְרִי.", "בָּשָׂר", "וְדָם", "יֵשׁ", "לוֹ", "פַּטְרוֹן.", "אָמְרוּ", "לוֹ", "הֲרֵי", "נִתְפַּס", "בֶּן", "בֵּיתְךָ", "אָמַר", "הֲרֵי", "אֲנִי", "מִתְקַיֵּים", "עָלָיו.", "אָמְרוּ", "לוֹ", "הֲרֵי", "הוּא", "יוֹצֵא", "לִידוֹן.", "אָמַר", "לָהֶן", "הֲרֵי", "אֲנִי", "מִתְקַיֵּים", "עָלָיו.", "אָמְרוּ", "לוֹ", "הֲרֵי", "הוּא", "מוּשְׁלָךְ", "לַמַּיִם.", "הֵיכַן", "הוּא", "וְהֵיכַן", "פַּטְרוֹנוֹ.", "אֲבָל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "הִצִּיל", "אֶת", "יוֹנָה", "מִמְּעֵי", "הַדָּגָה.", "הֲרֵי", "הוּא", "אוֹמֵר", "וַיֹּאמֶר", "יי", "לַדָּג", "וַיָּקֵא", "אֶת", "יוֹנָה."]

abbrev protects (divine : Bool) (stage : Nat) : Bool := divine || decide (stage < 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוּדָן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 3 = ["בְּשֵׁם", "רִבִּי", "יִצְחָק"]) else
  if p = «jonah» then decide ((words.drop 50).take 2 = ["אֶת", "יוֹנָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 7).take 4 = ["בָּשָׂר", "וְדָם", "יֵשׁ", "לוֹ"]) ∧
    (protects false 1 = true ∧ protects false 2 = true ∧ protects false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 49).take 4 = ["הִצִּיל", "אֶת", "יוֹנָה", "מִמְּעֵי"]) ∧
    (protects true 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PatronWhoCannotSave
