import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:2:34–35. The first flag marks appointment by word of mouth, the second anointing. The first flag marks such a woman, the second the lenient view of two tannaim named in the paragraph without their fathers’ names. -/
namespace Talmud.AppointedByWordOfMouth
open Catalog

def paragraph34 : List String := ["וְכִפֶּר", "הַכֹּהֵן", "אֲשֶׁר", "יִמְשַׁח", "אוֹתוֹ.", "מַה", "תַלְמוּד", "לוֹמַר.", "לְפִי", "שֶׁכָּל", "הַפָּרָשָׁה", "נֱאֶמְרָה", "בְאַהֲרֹן.", "אֵין", "לִי", "אֶלָּא", "מְשׁוּחַ", "בְשֶׁמֶן", "הַמִּשְׁחָה.", "מְרוּבֶּה", "בְגָדִים", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "וַאֲשֶׁר", "יְמַלֵּא", "אֶת", "יָדוֹ.", "וּמְנַיִין", "לְרַבּוֹת", "אַחֵר", "הַמִּתְמַנֶּה.", "תַּלְמוּד", "לוֹמַר", "וְכִפֶּר", "הַכֹּהֵן.", "בַּמֶּה", "הוּא", "מִתְמַנֶּה.", "רַבָּנִן", "דְּקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף.", "בְּפֶה.", "אָמַר", "רִבִּי", "זְעִירָא.", "הָדָא", "אָמְרָה", "שֶׁמְמַנִּין", "זְקֵינִים", "בַּפֶּה.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "חֲזוֹר", "בָּךְ", "בְּאַרְבָּעָה", "דְבָרִים", "שֶׁהָיִיתָ", "אוֹמֵר", "וְנַעַשְׂךָ", "אַב", "בֵּית", "דִּין", "לְיִשְׂרָאֵל."]
def paragraph35 : List String := ["הוּא.", "לֹא", "הַמֶּלֶךְ.", "הוּא.", "לֹא", "הַנָּשִׂיא.", "הוּא.", "לְרַבּוֹת", "כֹּהֵן", "מְשׁוּחַ", "מִלְחָמָה.", "אִשָּׁה", "בִבְתוּלֶיהָ", "יִקָּח.", "פְּרָט", "לְבוֹגֶרֶת", "שֶׁכָּלוּ", "בְתוּלֶיהָ.", "רִבִּי", "לָעְזָר", "וְרִבִּי", "שִׁמְעוֹן", "מַכְשִׁירִין", "בְּבוֹגֶרֶת.", "רִבִּי", "יִצְחָק", "שָׁאַל.", "אַף", "בִּשְׁאָר", "כָּל", "הַדְּבָרִים", "כֵּן.", "קוֹמֵץ", "וְאַחֵר", "מַקְטִיר.", "וּמְקַבֵּל", "וְאַחֵר", "זוֹרֵק.", "שׂוֹרֵף", "וְאֵחֵר", "יַזֶּה.", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יִצְחָק.", "עָשׂוּ", "אוֹתָהּ", "חַטָּאת", "גְדוֹלָה", "שֶׁלֹּא", "נוֹדְעָה", "לָרַבִּים.", "הָדָא", "אָמְרָה.", "קוֹמֵץ", "וְאַחֵר", "מַָקְטִיר.", "מְקַבֵּל", "וְאַחֵר", "זוֹרֵק.", "שׁוֹרֵף", "וְאַחֵר", "יַזֶּה.", "רִבִּי", "בֶּרֶכְיָה", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "רִבִּי", "יִצְחָק", "שָׁאַל.", "הָיָה", "עוֹמֵד", "וּמַקְרִיב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "וְנוֹדַע", "שֶׁהוּא", "בֶּן", "גְּרוּשָׁה", "אוֹ", "בֶן", "חֲלוּצָה.", "מֵת", "עֲבַד", "לָהּ.", "שֶׁמֵּת", "וְיַחֲזוֹר", "הָרוֹצֵחַ", "לִמְקוֹמוֹ", "אוֹ", "יֵעָשֶׂה", "כְמוֹ", "שֶׁנִּגְמַר", "דִּינוֹ", "בְלֹא", "כֹהֵן", "גָּדוֹל.", "וְאַל", "יֵצֵא", "מִשָּׁם", "לְעוֹלָם."]

def words : List String := paragraph34 ++ paragraph35
abbrev appointed (spoken anointed : Bool) := spoken || anointed
abbrev highPriestMayMarry (adult lenientView : Bool) := !adult || lenientView

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 42).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף."]) else
  if p = «rav-zera» then decide ((words.drop 47).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 115).take 5 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם"]) else
  if p = «rabbi-berekhyah» then decide ((words.drop 140).take 3 = ["רִבִּי", "בֶּרֶכְיָה", "רִבִּי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((paragraph34.drop 12).take 1 = ["בְאַהֲרֹן."]) else
  if p = «rebbi-hiyya-b-ada» then decide ((paragraph34.drop 56).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אָדָא."]) else
  if p = «rabbi-elazar-b-shamua» then decide ((paragraph35.drop 18).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «shimon-bar-yochai» then decide ((paragraph35.drop 20).take 2 = ["וְרִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yitzhak» then decide ((paragraph35.drop 24).take 4 = ["רִבִּי", "יִצְחָק", "שָׁאַל.", "אַף"]) else
  false

theorem textualCase (a : Bool) :
    (participant «aaron» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     (words.drop 50).take 4 = ["הָדָא", "אָמְרָה", "שֶׁמְמַנִּין", "זְקֵינִים"]) ∧
    (appointed true a = true ∧ (appointed false a = true ↔ a = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v : Bool) :
    (participant «aaron» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     (words.drop 88).take 3 = ["פְּרָט", "לְבוֹגֶרֶת", "שֶׁכָּלוּ"]) ∧
    (highPriestMayMarry true v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AppointedByWordOfMouth
