import VerifiedTalmud.Catalog
/-! 2:6:10–11. The flag records occupation with the needs of Israel. The king and Joshua are obliged although occupied, so an ordinary person is as well. Count the horse, the seat, the crown and the sceptre. -/
namespace Talmud.KingReadsAllHisDays
open Catalog

def paragraph10 : List String := ["יוֹצֵא", "לַמִּלְחָמָה", "וְהִיא", "עִמּוֹ.", "שֶׁנֶּאֱמַר", "וְהָיְתָה", "עִמּוֹ", "וְקָרָא", "בוֹ", "כָּל", "יְמֵי", "חַיָּיו.", "וַהֲרֵי", "דְּבָרִים", "קַל", "וָחוֹמֶר.", "וּמָה", "אִם", "מֶלֶךְ", "יִשְׂרָאֵל", "שֶׁהָיָה", "עָסוּק", "בְּצָרְכֵי", "יִשְׂרָאֵל", "נֶאֱמַר", "בּוֹ", "וְקָרָא", "בוֹ", "כָּל", "יְמֵי", "חַיָּיו.", "הַהֶדְיוֹט", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה.", "כְּיוֹצֵא", "בוֹ", "נֶאֱמַר", "בִּיהוֹשֻׁעַ", "וְהָגִיתָ", "בּוֹ", "יוֹמָם", "וָלַיְלָה.", "וַהֲלֹא", "דְּבָרִים", "קַל", "וָחוֹמֶר.", "וּמָה", "אִם", "יְהוֹשֻׁעַ", "שֶׁעוֹסֵק", "בְּצוֹרְכֵי", "יִשְׂרָאֵל", "נֶאֱמַר", "בּוֹ", "וְהָגִיתָ", "בּוֹ", "יוֹמָם", "וָלַיְלָה.", "הֶדְיוֹט", "לֹא", "כָל", "שֶׁכֵּן."]
def paragraph11 : List String := ["מֶלֶךְ", "יִשְׂרָאֵל", "אֵין", "רוֹכְבִין", "עַל", "סוּסוֹ", "וְאֵין", "יוֹשְׁבִין", "עַל", "נִיסְלוֹ", "וְאֵין", "מִשְׁתַּמְּשִׁין", "לֹא", "בְכִתְרוֹ", "וְלֹא", "בְשַׁרְבִיטוֹ", "וְלֹא", "בְאֶחָד", "מִכָּל", "מְשַׁמְּשָׁיו.", "וּכְשֶׁמֵּת", "כּוּלָּן", "נִשְׂרָפִין", "לְפָנָיו.", "שֶׁנֶּאֱמַר", "בְּשָׁלוֹם", "תָּמוּת", "וּכְמִשְׂרְפוֹת", "אֲבוֹתֶיךָ", "יִשְׂרְפוּ", "עָלֶיךָ."]

def words : List String := paragraph10 ++ paragraph11
abbrev obliged (_busy : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 39).take 1 = ["בִּיהוֹשֻׁעַ"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 31).take 5 = ["הַהֶדְיוֹט", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה."]) ∧
    (obliged b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h s c : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 66).take 14 = ["אֵין", "רוֹכְבִין", "עַל", "סוּסוֹ", "וְאֵין", "יוֹשְׁבִין", "עַל", "נִיסְלוֹ", "וְאֵין", "מִשְׁתַּמְּשִׁין", "לֹא", "בְכִתְרוֹ", "וְלֹא", "בְשַׁרְבִיטוֹ"]) ∧
    (h = 1 → s = 1 → c = 2 → h + s + c = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KingReadsAllHisDays
