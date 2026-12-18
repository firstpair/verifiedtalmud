import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:5:11. Rav Ḥisda requires intent for the middle when extending possession between extremes of a convert’s estate. The passage raises an objection.
MODEL: Test the necessary intent condition only. Model a row of parcels by inclusive endpoints and a contiguous block of intentions. No sufficiency for actual acquisition.
-/
namespace Talmud.InterveningFieldIntent
open Catalog

def test (v : Person) (first last low high : Nat) := v=«rav-chisda» ∧ first≤last ∧ low≤first ∧ last≤high

def attribution11 : List String := ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הָיוּ", "לוֹ", "שְׁתֵּי", "שָׂדוֹת", "אַחַת", "בִּיהוּדָה", "וְאַחַת", "בְּגָלִיל.", "הֶחֱזִיק", "בְּזוֹ", "שֶׁבִּיהוּדָה", "לִזְכוֹת", "בְּזוֹ", "שֶׁבְּגָלִיל.", "אוֹ", "בְּזוֹ", "שֶׁבְּגָלִיל", "לִזְכוֹת", "בְּזוֹ", "שֶׁבִּיהוּדָה.", "קָנָה.", "וּבְנִיכְסֵי", "הַגֵּר", "לֹא", "קָנָה", "אֲפִילוּ", "מֵיצַר", "בֵּנְתַיִים.", "רִבִּי", "זְעִירָא", "בְעָא", "קוֹמֵי", "רִבִּי", "יָסָא.", "נִתְכַּוֵון", "לִקְנוֹת", "מִן", "הַמֵּיצַר", "וּשְׁרַע", "מִינֵּיהּ.", "רַב", "חִסְדָּא", "אָמַר.", "נִיכְסֵי", "הַגֵּר.", "הֶחֱזִיק", "בִּצְפוֹנָן", "עַל", "מְנָת", "לִזְכוֹת", "בִּדְרוֹמָן.", "בִּדְרוֹמָן", "עַל", "מְנָת", "לִזְכוֹת", "בִּצְפוֹנָן", "לֹא", "נִתְכַּוֵון", "לִקְנוֹת", "בְּאֶמצָעִיתָן.", "לֹא", "קָנָה", "עַד", "שָׁעָה", "שֶׁיִּתְכַּוֵּין", "לִקְנוֹת", "בְּאֶמְצָעִיתָן.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רַב", "חִסְדָּא.", "גֵּר", "שֶׁמֵּת", "וּבִיזְבְּזוּ", "יִשְׂרָאֵל", "אֶת", "נְכָסָיו.", "הַמַּחֲזִיק", "בַּקַּרְקַע", "חַיָיב", "בַּכֹּל.", "הַמַּחֲזִיק", "בַּקָּמָה", "חַיָיב", "בְּלֶקֶט", "שִׁכְחָה", "וּפֵיאָה", "וּפָטוּר", "מִן", "הַמַּעְשְׂרוֹת.", "וְאֵין", "אֲוֵיר", "מַפְסִיק", "בֵּין", "שִׁיבּוֹלֶת", "לְשִׁיבּוֹלֶת.", "תַּמָּן", "תַּנִּינָן.", "אִם", "הָיָה", "מְחוּבָּר", "לְקַרְקַע", "וְתָלַשׁ", "כָּל", "שֶׁהוּא", "קָנָה.", "שְׁמוּאֵל", "אָמַר.", "לֹא", "קָנָה", "אֶלָּא", "אוֹתוֹ", "קֶלַח", "בִּלְבַד.", "וְהָתְנַן", "אִם", "הָיָה", "מְחוּבָּר", "לְקַרְקַע", "וְתָלַשׁ", "כָּל", "שֶׁהוּא", "קָנָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "קִיְימָהּ", "רִבִּי", "אֶבודַומָא", "נְחוּתָא", "מוֹדֶה", "שְׁמוּאֵל", "בְּנִיכְסֵי", "הַגֵּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution11.drop 0).take 3 = ["רִבִּי", "יָסָא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution11.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-zera» then decide ((attribution11.drop 33).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «shmuel-(amora)» then decide ((attribution11.drop 112).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution11.drop 130).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  if p = «rav-eudaimon-the-emigrant» then decide ((attribution11.drop 133).take 3 = ["רִבִּי", "אֶבודַומָא", "נְחוּתָא"]) else
  false

theorem criterion (a b l h x : Nat) (k : test «rav-chisda» a b l h) (p : a≤x) (q : x≤b) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-zera» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-eudaimon-the-emigrant» = true) ∧
    (test «rav-chisda» a x l h ∧ test «rav-chisda» x b l h ∧ l≤x ∧ x≤h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c l h : Nat) (p : a≤b) (q : b≤c) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-zera» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-eudaimon-the-emigrant» = true) ∧
    (test «rav-chisda» a c l h ↔ test «rav-chisda» a b l h ∧ test «rav-chisda» b c l h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.InterveningFieldIntent
