import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:20–21. The flags record whether the priests asked him about the priestly blessing and about the meal while a corpse was in the synagogue. The flag marks going to see a king. The story of Rabbi Ḥiyya bar Abba and Diocletian is the illustration. Other purposes are outside this model. -/
namespace Talmud.MealQuestionRebuke
open Catalog

def paragraph20 : List String := ["רִבִּי", "אַבָּהוּ", "הֲוָא", "יָתִיב", "מַתְנֵי", "בִכְנִישְׁתָּא", "מֶרְדְּתָה", "בְּקֵיסַרִין", "וַהֲוָה", "תַמָּן", "מֵיתָא.", "אָתַת", "עָנְתָא", "דִנְשִׂיאוּת", "כַּפַּיִם", "וְלָא", "שָׁאֲלוּן", "לֵיהּ.", "אָתַת", "עָנְתָא", "דְמֵיכְלָא", "וְשָׁאֲלוּן", "לֵיהּ.", "אָמַר", "לוֹן", "עַל", "נְשִׂיאוּת", "כַּפַּיִם", "לָא", "שְׁאִילְתּוּן", "לִי", "וּלְמֵיכְלָא", "שָׁאֲלְתּוּן", "לִי.", "כֵּיוָן", "דְּשָׁמְעוּן", "כֵּן", "הֲוָה", "כָל", "חַד", "וְחַד", "שָׁבַק", "גַּרְמֵיהּ", "וְעָרַק."]
def paragraph21 : List String := ["אָמַר", "רִבִּי", "יַנּאַי", "מִטָּמֵא", "כֹהֵן", "לִרְאוֹת", "אֶת", "הַמֶּלֶךְ.", "כַּד", "סְלִיק", "דִּוֹקְלֵטִיַינוֹס", "מַלְכָּא", "לְהָכָא", "חָמוּן", "לְרִבִּי", "חִיָיא", "בַּר", "אַבָּא", "מִיפְסַע", "עַל", "קִיבְרֵיהּ", "דְּצוֹר", "בְּגִין", "מֵיחְמָינֵיהּ.", "רִבִּי", "חִזְקִיָּה", "וְרִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִצְוָה", "לִרְאוֹת", "גְּדוֹלֵי", "מַלְכוּת", "לִכְשֶׁתָּבוֹא", "מַלְכוּת", "בֵּית", "דָּוִד", "יְהֵא", "יוֹדֵעַ", "לְהַפְרִישׁ", "בֵּין", "מַלְכוּת", "לְמַלְכוּת."]

def words : List String := paragraph20 ++ paragraph21
abbrev rebuke (askedBlessing askedMeal : Bool) := !askedBlessing && askedMeal
abbrev mayDefile (toSeeKing : Bool) := toSeeKing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yannai» then decide ((words.drop 46).take 1 = ["יַנּאַי"]) else
  if p = «diocletian» then decide ((words.drop 54).take 1 = ["דִּוֹקְלֵטִיַינוֹס"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 59).take 3 = ["חִיָיא", "בַּר", "אַבָּא"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 69).take 1 = ["חִזְקִיָּה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 71).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 74).take 1 = ["יוֹחָנָן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((paragraph21.drop 37).take 2 = ["בֵּית", "דָּוִד"]) else
  false

theorem textualCase (a m : Bool) :
    (participant «king-david» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «diocletian» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 6 = ["עַל", "נְשִׂיאוּת", "כַּפַּיִם", "לָא", "שְׁאִילְתּוּן", "לִי"]) ∧
    (rebuke a m = true ↔ a = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (a b : Bool) :
    (participant «king-david» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «diocletian» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 4 = ["מִטָּמֵא", "כֹהֵן", "לִרְאוֹת", "אֶת"] ∧
     (words.drop 85).take 3 = ["לְהַפְרִישׁ", "בֵּין", "מַלְכוּת"]) ∧
    (mayDefile a = mayDefile b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MealQuestionRebuke
