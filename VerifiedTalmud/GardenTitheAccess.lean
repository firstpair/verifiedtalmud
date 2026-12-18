import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:3:9. Rabbi Akiva has one garden entrance closed and invokes the verse to answer a proposed student proxy.
MODEL: For the priest assume only the clean route is usable personally and a proxy can use either open route. Distinguish access from legal entitlement.
-/
namespace Talmud.GardenTitheAccess
open Catalog

def test (v : Person) (clean other proxy : Prop) := v=«rabbi-akiva» ∧ (clean ∨ ((clean ∨ other) ∧ proxy))

def attribution9 : List String := ["רִבִּי", "אַבָּהוּ", "אָמַר", "אִיתְפַּלְּגוּן", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "חֲנַנְיָה", "וְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "חֲנַנְיָה", "אָמַר", "אֵין", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָה.", "וְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "אָמַר", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָה.", "מָתִיב", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "חֲנַנְיָה", "לְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "וְהָא", "כְתִיב", "וַאֲכַלְתֶּם", "אוֹתוֹ", "בְּכָל", "מָקוֹם", "בּוֹא", "וְאוֹכְלוֹ", "עִמּוֹ", "בַּקֶּבֶר.", "אָמַר", "לֵיהּ", "מַהוּ", "בְּכָל", "מָקוֹם", "בַּעֲזָרָה.", "אְמַר", "לֵיהּ", "וְהָכְתִיב", "אַתֶּם", "וּבֵיתְכֶם", "וְאִשָּׁה", "נִכְנֶסֶת", "לָעֲזָרָה.", "רִבִּי", "בָּא", "הֲוָה", "מִשְׁתָּעֵי", "הַהֵן", "עוֹבְדָא.", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "הֲוָה", "יְלִיף", "מֵיסַב", "מַעְשְׂרָא", "דְחָדָא", "גִינָּה.", "וְהָיָה", "לְאוֹתָהּ", "גִּינָּה", "שְׁנֵי", "פְתָחִים", "אֶחָד", "לִמְקוֹם", "טוּמְאָה", "וְאֶחָד", "פָּתוּחַ", "לִמְקוֹם", "טָהֳרָה.", "נְפַק", "רִבִּי", "עֲקִיבָה", "לְגַבֵּיהּ", "אָמַר", "לֵיהּ", "פְּתַח", "הָהֵן", "וּסְתוֹם", "הָהֵן.", "אִין", "אֲתָא", "אֲמַר", "לֵהּ", "בֹּא", "בְדֶרֶךְ", "הַזּוֹ.", "אָמַר", "לֵיהּ", "אִין", "שְׁלַח", "תַּלְמִידֵיהּ", "אֱמוֹר", "לֵיהּ", "אַתֶּם", "כְּתִיב.", "שָׁמַע", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "וְאָמַר", "מִרְצֻעָה", "דַּעֲקִיבָה", "בֶּן", "יוֹסֵף", "בָּא", "לְכָאן.", "בְּאוֹתָהּ", "שָׁעָה", "הֶחֱזִיר", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "כָּל", "הַמַּעְשְׂרוֹת", "שֶׁנָּטַל.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "לָעְזָר", "בְּשֵׁרוּתָה", "בֶּעָיָא", "מוֹלֵיי", "סִבָא", "דְּקִיסָּה", "מִינֵיהּ", "וּבֵיהּ", "כָּל", "גּוּמְרָה", "דְלָא", "כְוִיָּה", "בְשַׁעְתָּהּ", "לָא", "כְוִיָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution9.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution9.drop 12).take 5 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "חֲנַנְיָה", "אָמַר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution9.drop 21).take 5 = ["וְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "אָמַר"]) else
  if p = «rabbi-abba» then decide ((attribution9.drop 62).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((attribution9.drop 139).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "לָעְזָר"]) else
  false

theorem criterion (c o : Prop) :
    (participant «rabbi-abahu» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yitzhak-b-elazar» = true) ∧
    (test «rabbi-akiva» c o True ∧ ¬test «rabbi-akiva» c o False ↔ o ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c p : Prop) :
    (participant «rabbi-abahu» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yitzhak-b-elazar» = true) ∧
    ((∀ o : Prop, ¬test «rabbi-akiva» c o p) ↔ ¬c ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test] using h True
  · intro h o
    simp [test] <;> grind

end Talmud.GardenTitheAccess
