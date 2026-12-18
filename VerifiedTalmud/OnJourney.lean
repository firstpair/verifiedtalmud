import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OnJourney
open Catalog
set_option autoImplicit false

def slippers (p : Person) (c l f : Prop) := p=«rav-chisda» ∧ ((c ↔ ¬l) ∧ (f ↔ c))

def attribution8 : List String := ["בִּנְעִילַת", "סַנְדָּל.", "תַּנֵּי.", "כָּל", "אֵילּוּ", "שֶׁאָמְרוּ", "אֲסוּרִין", "בִּנְעִילַת", "סַנְדָּל.", "יָצָא", "לַדֶּרֶךְ", "נוֹעֵל.", "הִגִּיעַ", "לְכַרַךְ", "חוֹלֵץ.", "וְכֵן", "בְּאָבֵל", "וְכֵן", "בִּמְנודֶּה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יוֹצְאִין", "בְּאִנְפִּילִיָּא", "בְּיוֹם", "הַכִּיפּוּרִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "יוֹצְאִין.", "אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דְּאָמַר.", "יוֹצְאִין.", "בְּאִנְפִּילִיָּא", "שֶׁלְבֶּגֶד.", "מָאן", "דְּאָמַר.", "אֵין", "יוֹצְאִין.", "בְּאִנְפִּילִיָּיא", "שֶׁלְעוֹר.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "סְלַק", "גַּבֵּי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְּלֵילֵי", "צוֹמָא", "רַבָּא.", "נְפַק", "לְגַבֵּיהּ", "לְבִישׁ", "סוֹלְיָיסֵיהּ.", "אָמַר", "לֵיהּ.", "מָהוּ", "הָכֵין.", "אָמַר", "לֵיהּ.", "אַיסְתְּנֵיס", "אָנִי.", "רִבִּי", "יְהוֹשֻׁעַ", "בַּר", "נַחְמָן", "סְלַק", "גַּבֵּי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לִֵוי", "בְּלֵילֵי", "תַעֲנִיתָה.", "נְפַק", "לְגַבֵּהּ", "לְבוּשׁ", "סוֹלְיָיסֵיהּ.", "אָמַר", "לֵיהּ.", "מָהוּ", "הָכֵין.", "אָמַר", "לֵיהּ.", "אַיסְתְּנֵיס", "אָנִי.", "רִבִּי", "שַׁמַּי", "חֲמוּנֵיהּ", "נְפַק", "לְבִישׁ", "סוֹלְיָיסֵיהּ", "בְּלֵילֵי", "תַעֲנִיתָה.", "חַד", "תַּלְמִיד", "מִן", "דְּרִבִּי", "מָנָא", "הוֹרֵי", "לְחַד", "מִן", "קְרִיבוֹי", "דִנְשִׂיָיא", "לְמִילְבּוֹשׁ", "סוֹלְיָיסֵיהּ.", "אֲמַר", "לֵיהּ.", "מִן", "הָדָא.", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "אַיסְתְּנֵיס", "אֲנִי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahman» then decide ((attribution8.drop 45).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution8.drop 50).take 7 = ["גַּבֵּי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְּלֵילֵי", "צוֹמָא"]) else
  if p = «joshua-bar-nahman-footwear» then decide ((attribution8.drop 70).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בַּר", "נַחְמָן"]) else
  if p = «rebbi-shammai» then decide ((attribution8.drop 94).take 2 = ["רִבִּי", "שַׁמַּי"]) else
  if p = «mana-footwear» then decide ((attribution8.drop 105).take 2 = ["דְּרִבִּי", "מָנָא"]) else
  false

theorem material (c l f : Prop) (x : slippers «rav-chisda» c l f) : (participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «joshua-bar-nahman-footwear» = true ∧
     participant «rebbi-shammai» = true ∧
     participant «mana-footwear» = true) ∧
    ((f ↔ ¬l) ∧ (¬f → l)) := by
  refine ⟨by decide, ?_⟩
  unfold slippers at *
  grind

theorem reconcile (c l f : Prop) (u v : Prop) (x : slippers «rav-chisda» c l f) (y : slippers «rav-chisda» u v (¬f)) : (participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «joshua-bar-nahman-footwear» = true ∧
     participant «rebbi-shammai» = true ∧
     participant «mana-footwear» = true) ∧
    ((c ↔ v) ∧ (u ↔ l)) := by
  refine ⟨by decide, ?_⟩
  unfold slippers at *
  grind

end Talmud.OnJourney
