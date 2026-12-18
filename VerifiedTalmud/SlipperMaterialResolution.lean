import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:1:9. Rav Hisda reconciles the slipper traditions by distinguishing cloth from leather.
MODEL: Assume mutually exclusive pure materials for each slipper and test a pair for joint eligibility.
-/
namespace Talmud.SlipperMaterialResolution
open Catalog

def test (v : Person) (x y : Prop) := v=«rav-chisda» ∧ (x ∧ y)

def attribution9 : List String := ["וּבִנְעִילַת", "הַסַּנְדָּל.", "תַּנֵּי.", "כָּל", "אֵילּוּ", "שֶׁאָמְרוּ.", "אֲסוּרִין", "בִּנְעִילַת", "הַסַּנְדָּל.", "יָצָא", "לַדֶּרֶךְ", "נוֹעֵל.", "הִגִּיעַ", "לְכַרַךְ", "חוֹלֵץ.", "וְכֵן", "בְּאָבֵל", "וְכֵן", "בִּמְנודֶּה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יוֹצְאִין", "בִּאִמְפִּלִיָּא", "בְּיוֹם", "הַכִּיפּוּרִים.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "יוֹצְאִין.", "אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דָּמַר.", "יוֹצְאִין.", "בִּאִמְפִּלִיָּא", "שֶׁל", "בֶּגֶד.", "וּמָאן", "דָּמַר.", "אֵין", "יוֹצְאִין.", "בִּאִמְפִּלִיָּא", "שֶׁל", "עוֹר.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "סְלַק", "לְגַבֵּי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְּלֵילֵי", "צוֹמָא", "רַבָּא.", "נְפַק", "לְגַבֵּי", "לְבוּשׁ", "סוֹלְיָסָה.", "אָמַר", "לֵיהּ.", "מָה", "הוּא", "דֵין.", "אָמַר", "לֵיהּ.", "אַיסְתְּנֵיס", "אָנָא.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "סְלַק", "לְגַבֵּיהּ", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְּלֵילֵי", "תַעֲנִיתָא.", "נְפַק", "לְגַבֵּיהּ.", "לְבוּשׁ", "סוֹלְיָסָה.", "אָמַר", "לֵיהּ.", "מָה", "הוּא", "דֵין.", "אָמַר", "לֵיהּ.", "אַיסְתְּנֵיס", "אָנִי.", "רִבִּי", "סִמַיי", "חֲמוּנֵהּ", "נְפִיק", "בְּלֵילֵי", "תַעֲנִיתָא", "לְבוּשׁ", "סוֹלְיָסָה.", "חַד", "תַּלְמִיד", "מִן", "דְּרִבִּי", "מָנָא", "הוּרֵי", "לְחַד", "מִן", "קְרִיבוֹיי", "דִנְשִׂיָא", "לְמַלְבֵּשׁ", "סוֹלְיָסָה.", "אֲמַר", "לֵיהּ.", "אַן", "מִן", "הָדָה.", "אֲמַר", "לֵיהּ.", "מִן", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הוּא.", "אֲמַר", "לֵיהּ.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אַיסְתְּנֵיס", "הֲוָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahman» then decide ((attribution9.drop 47).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution9.drop 52).take 5 = ["לְגַבֵּי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution9.drop 73).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rebbi-simai» then decide ((attribution9.drop 98).take 2 = ["רִבִּי", "סִמַיי"]) else
  if p = «mana-slippers» then decide ((attribution9.drop 109).take 2 = ["דְּרִבִּי", "מָנָא"]) else
  false

theorem criterion (x y : Prop) :
    (participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rebbi-simai» = true ∧
     participant «mana-slippers» = true) ∧
    (¬test «rav-chisda» x y ∧ ¬test «rav-chisda» (¬x) (¬y) ↔ (x ↔ ¬y)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y : Prop) :
    (participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rebbi-simai» = true ∧
     participant «mana-slippers» = true) ∧
    (¬test «rav-chisda» x y ∧ test «rav-chisda» True y ↔ ¬x ∧ y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SlipperMaterialResolution
