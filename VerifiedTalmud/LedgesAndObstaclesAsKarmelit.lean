import VerifiedTalmud.Catalog
/-! 1:1:25. Three handbreadths. Rabbi Zeira reports the same status for the passages between the columns. Whatever hinders treading in the public domain is a karmelit, and this is needed for what is lower than three. -/
namespace Talmud.LedgesAndObstaclesAsKarmelit
open Catalog

def words : List String := ["רִבִּי", "זְעִירָה", "בְשֵׁם", "רַב", "יְהוּדָה", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "חִינְנָא", "בְשֵׁם", "רַב", "חֲנִינָה.", "סִימְטִיּוֹת", "שֶׁבֵּין", "הְעֲמוּדִים", "נִידוֹנִין", "כְּכַרְמְלִית.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "חִיָיה", "בַּר", "יְהוּדָה", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "פִּירְחֵי", "הָעֲמוּדִים", "נִידּוֹנִין", "כְכַרְמְלִית.", "לָכֵן", "צְרִיכָה", "בִּגְבוֹהִין", "שְׁלֹשָׁה.", "חִיָיה", "בְרֵיהּ", "דְּרַב.", "כָּל", "הַמְעַכֵּב", "דְּרִסָה", "בִּרְשׁוֹת", "הָרַבִּים", "נִידוֹנִין", "כְּכַרְמְלִית.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "אֲפִילוּ", "קוֹצִין", "אֲפִילוּ", "זְכוּכִית.", "לָכֵן", "צְרִיכָה", "בְּשֶׁאֵינָן", "גְּבוֹהִין", "שְׁלֹשָׁה."]

abbrev karmelit (height : Nat) (hindersTreading : Bool) : Bool := decide (3 ≤ height) || hindersTreading

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["רִבִּי", "זְעִירָה", "בְשֵׁם"]) else
  if p = «rebbi-samuel-b-hiyya-b-jehudah» then decide ((words.drop 18).take 6 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "חִיָיה", "בַּר", "יְהוּדָה"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 35).take 3 = ["חִיָיה", "בְרֵיהּ", "דְּרַב."]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-samuel-b-hiyya-b-jehudah» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 27).take 8 = ["פִּירְחֵי", "הָעֲמוּדִים", "נִידּוֹנִין", "כְכַרְמְלִית.", "לָכֵן", "צְרִיכָה", "בִּגְבוֹהִין", "שְׁלֹשָׁה."]) ∧
    (karmelit 3 false = true ∧ karmelit 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-samuel-b-hiyya-b-jehudah» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 38).take 6 = ["כָּל", "הַמְעַכֵּב", "דְּרִסָה", "בִּרְשׁוֹת", "הָרַבִּים", "נִידוֹנִין"]) ∧
    (karmelit 2 true = true ∧ karmelit 0 true = true ∧ karmelit 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LedgesAndObstaclesAsKarmelit
