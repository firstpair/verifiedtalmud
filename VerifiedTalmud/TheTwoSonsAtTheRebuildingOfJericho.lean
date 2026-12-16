import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10:8:3. Keep Hiel and his sons distinct from the passage’s references to Jehoshaphat and Benjamin. Follow the translated attribution of the two sons without inferring a direct father-son link between Jehoshaphat and Hiel. The closing attribution gives the channel of the earlier word. The two names in it are separate from the two sons in the account. -/
namespace Talmud.TheTwoSonsAtTheRebuildingOfJericho
open Catalog

def words : List String := ["כָּתוּב", "בְּיָמָיו", "בָּנָה", "חִיאֵל", "בֵּית", "הָאֱלִי", "אֶת", "יְרִיחוֹ.", "חִיאֵל", "מִן", "דִּיְהוֹשָׁפָט.", "יְרִיחוֹ", "מִן", "דְּבִנְיָמִין.", "אֶלָּא", "מְלַמֵּד", "שֶׁמְגַלְגְּלִין", "אֶת", "הַחוֹבָה", "עַל", "יְדֵי", "חַיָיב.", "וְכֵן", "הוּא", "אוֹמֵר", "בַּאֲבִירָם", "בְּכוֹרוֹ", "יִסְּדָהּ", "וּבִשְׂגוּב", "צְעִירוֹ.", "[בַּאֲבִירָם", "בְּכוֹרוֹ", "לֹא", "הָיָה", "לֹו", "מְאַיִן", "לְלַמֵּד.", "וּבִשְׂגוּב]", "הָרָשָׁע", "הָיָה", "לֹו", "מְאַיִין", "לְלַמֵּד.", "לְפִי", "שֶׁרָצוּ", "לְרַבּוֹת", "אֶת", "מָמוֹנָן", "נִשְׁלְטָה", "בָהֶן", "מְאֵירָה", "וְהָיוּ", "מִתְמוֹטְטִין", "וְהוֹלְכִין.", "לְקַיֵים", "מַה", "שֶׁנֶּאֱמַר", "כִּדְבַר", "יְי", "אֱלֹהֵי", "יִשְׂרָאֵל", "אֲשֶׁר", "דִּבֶּר", "בְּיַד", "יְהוֹשֻׁעַ", "בִּן", "נוּן."]

abbrev family1174 := [«chiel», «aviram-son-of-hiel», «seguv-son-of-hiel»]
abbrev stages1174 := [«aviram-son-of-hiel»,«seguv-son-of-hiel»]
abbrev warning1174 := [«joshua»,«nun1»]

def inPassage (p : Person) : Bool :=
  if p = «chiel» then decide ((words.drop 3).take 1 = ["חִיאֵל"]) else
  if p = «yehoshafat» then decide ((words.drop 10).take 1 = ["דִּיְהוֹשָׁפָט."]) else
  if p = «benjamin» then decide ((words.drop 13).take 1 = ["דְּבִנְיָמִין."]) else
  if p = «aviram-son-of-hiel» then decide ((words.drop 25).take 1 = ["בַּאֲבִירָם"]) else
  if p = «seguv-son-of-hiel» then decide ((words.drop 28).take 1 = ["וּבִשְׂגוּב"]) else
  if p = «joshua» then decide ((words.drop 64).take 1 = ["יְהוֹשֻׁעַ"]) else
  if p = «nun1» then decide ((words.drop 66).take 1 = ["נוּן."]) else
  false

theorem textualCase  :
    (inPassage «chiel» = true ∧
     inPassage «yehoshafat» = true ∧
     inPassage «benjamin» = true ∧
     inPassage «aviram-son-of-hiel» = true ∧
     inPassage «seguv-son-of-hiel» = true ∧
     inPassage «joshua» = true ∧
     inPassage «nun1» = true ∧
     (words.drop 1).take 7 = ["בְּיָמָיו", "בָּנָה", "חִיאֵל", "בֵּית", "הָאֱלִי", "אֶת", "יְרִיחוֹ."] ∧
     (words.drop 8).take 6 = ["חִיאֵל", "מִן", "דִּיְהוֹשָׁפָט.", "יְרִיחוֹ", "מִן", "דְּבִנְיָמִין."] ∧
     (words.drop 25).take 5 = ["בַּאֲבִירָם", "בְּכוֹרוֹ", "יִסְּדָהּ", "וּבִשְׂגוּב", "צְעִירוֹ."]) ∧
    (family1174.tail = stages1174 ∧ family1174.Nodup ∧ «yehoshafat» ∉ family1174 ∧ «benjamin» ∉ family1174) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «chiel» = true ∧
     inPassage «yehoshafat» = true ∧
     inPassage «benjamin» = true ∧
     inPassage «aviram-son-of-hiel» = true ∧
     inPassage «seguv-son-of-hiel» = true ∧
     inPassage «joshua» = true ∧
     inPassage «nun1» = true ∧
     (words.drop 25).take 5 = ["בַּאֲבִירָם", "בְּכוֹרוֹ", "יִסְּדָהּ", "וּבִשְׂגוּב", "צְעִירוֹ."] ∧
     (words.drop 57).take 10 = ["כִּדְבַר", "יְי", "אֱלֹהֵי", "יִשְׂרָאֵל", "אֲשֶׁר", "דִּבֶּר", "בְּיַד", "יְהוֹשֻׁעַ", "בִּן", "נוּן."]) ∧
    (stages1174 ++ warning1174 = [«aviram-son-of-hiel»,«seguv-son-of-hiel»,«joshua»,«nun1»] ∧ (stages1174 ++ warning1174).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoSonsAtTheRebuildingOfJericho
