import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:4:5. Rabbi Tanḥuma questions the grave reading because the rebuke addresses a lesser offense.
MODEL: State the interpretive premise explicitly that an adequate rebuke of the lesser would also mention a known greater offense.
-/
namespace Talmud.LesserRebukeArgument
open Catalog

def test (v : Person) (g l h : Prop) := v=«rabbi-tanhuma-b-abba» ∧ ((g ∧ l → h))

def attribution5 : List String := ["רִבִּי", "חִזְקִיָה", "בְשֵׁם", "רִבִּי", "אָחָא.", "רִבִּי", "חִיָיה", "דָרִישׁ", "שָׁלֹשׁ", "מִקְרָאוֹת", "לִשְׁבָח.", "וַתֵּשֶׁב", "בְּפֶתַח", "עֵינַיִם.", "וְאֶיפְשַׁר", "כֵּן.", "אֲפִילוּ", "זוֹנָה", "שֶׁבַּזּוֹנוֹת", "אֵינָהּ", "עוֹשָׂה", "כֵן.", "אֶלָּא", "שֶׁתָּלָת", "עֵינֶיהָ", "לַפֶּתַח", "שֶׁכָּל", "הָעֵינַיִם", "מְצַפּוֹת", "לוֹ.", "אָמְרָה", "לְפָנָיו.", "רִבּוֹן", "כָּל", "הָעוֹלָמִים.", "אַל", "אֵצֵא", "רֵיקָם", "מִן", "הַבַּיִת", "הַזֶּה.", "דָּבָר", "אַחֵר.", "בְּפֶתַח", "עֵינַיִם.", "שֶׁפִּיתְּחָה", "לוֹ", "אֶת", "הָעֵינַיִם.", "שֶׁאָמְרָה", "לוֹ.", "פְּנוּיָה", "אֲנִי", "וּטְהוֹרָה", "אֲנִי.", "וְעֵלִי", "זָקֵן", "מְאוֹד", "וגו׳.", "ישכיבון", "כְּתִיב.", "שֶׁהָיוּ", "הַנָּשִׁים", "מֵבִיאוֹת", "קִינֵּיהֶין", "לְטָהֵר", "לְבָתֵּיהֶן", "וְהָיוּ", "מַשְׁהִין", "אוֹתָן.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מַעֲלֶה", "עֲלֵיהֶן", "כְּאִילּוּ", "הֵן", "שׁוֹכְבִין", "אוֹתָן.", "אָמַר", "רִבִּי", "תַנְחוּמָא.", "הֲרֵי", "הִיא", "דּוּ", "מְקַנְתֵר", "לוֹן.", "לָמָּה", "תְבַעֲטוּן", "בְּזִבְחִי", "וּבְמִנְחָתִי.", "אִין", "תֵּימַר.", "עֲבֵירָה", "חֲמוּרָה", "יֵשׁ", "כָּאן.", "מַבְרִיחָן", "מִן", "הַחֲמוּרָה", "וּמְקַנְתְּרָן", "בַּקַּלָּה.", "וְלֹא", "הָלְכוּ", "בָנָיו", "אַחֲרָיו", "וַיַּטּוּ", "אַחֲרֵי", "הַבָּצַע.", "שֶׁהָיוּ", "נוֹטְלִין", "מַעֲשֵׂר", "וְדָנִין.", "אָמַר", "רִבִּי", "בְּרֶכְיָה.", "מַבְרַכְתָּא", "הָיְתָה", "עוֹבֶרֶת.", "וְהָיוּ", "מַנִיחִין", "צָרְכֵיהֶן", "שֶׁלְּיִשְׂרָאֵל", "וְהָיוּ", "הוֹלְכִין", "וְעוֹסְקִין", "בִּפְרַקְמַטַיָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((attribution5.drop 0).take 2 = ["רִבִּי", "חִזְקִיָה"]) else
  if p = «rav-aha» then decide ((attribution5.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "אָחָא."]) else
  if p = «rabbi-chiyya» then decide ((attribution5.drop 5).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «tamar» then decide ((attribution5.drop 11).take 3 = ["וַתֵּשֶׁב", "בְּפֶתַח", "עֵינַיִם."]) else
  if p = «eli» then decide ((attribution5.drop 55).take 1 = ["וְעֵלִי"]) else
  if p = «hofni» then decide ((attribution5.drop 59).take 2 = ["ישכיבון", "כְּתִיב."]) else
  if p = «pinchas-(son-of-eli)» then decide ((attribution5.drop 59).take 2 = ["ישכיבון", "כְּתִיב."]) else
  if p = «samuel-(prophet)» then decide ((attribution5.drop 102).take 4 = ["וְלֹא", "הָלְכוּ", "בָנָיו", "אַחֲרָיו"]) else
  if p = «rabbi-berekhyah» then decide ((attribution5.drop 114).take 2 = ["רִבִּי", "בְּרֶכְיָה."]) else
  false

theorem criterion (g l h : Prop) (q : test «rabbi-tanhuma-b-abba» g l h) (k : l) (r : ¬h) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «tamar» = true ∧
     participant «eli» = true ∧
     participant «hofni» = true ∧
     participant «pinchas-(son-of-eli)» = true ∧
     participant «samuel-(prophet)» = true ∧
     participant «rabbi-berekhyah» = true) ∧
    (¬g) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l h : Prop) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «tamar» = true ∧
     participant «eli» = true ∧
     participant «hofni» = true ∧
     participant «pinchas-(son-of-eli)» = true ∧
     participant «samuel-(prophet)» = true ∧
     participant «rabbi-berekhyah» = true) ∧
    (test «rabbi-tanhuma-b-abba» False l h ∧ ¬test «rabbi-tanhuma-b-abba» True l h ↔ l ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.LesserRebukeArgument
