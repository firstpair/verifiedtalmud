import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImmersionObjectionReading
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:1:10.
MODELING: Compare the earlier-day lapse explanation with Rav Huna's broader event class. Restrict the comparison to the two suggested triggers and a pending immersion. No practical guidance. -/

def narrow (p : Person) (previous : Prop) (forgot : Prop) (needed : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (needed → previous ∧ forgot)

def wide (p : Person) (previous : Prop) (forgot : Prop) (dream : Prop) (needed : Prop) := p=«rav-huna» ∧ (needed → previous ∧ forgot ∨ dream)

def attribution10 : List String := ["וּבְתַשְׁמִישׁ", "הַמִּיטָּה.", "אֲתִי", "חֲמִי.", "בִּרְחִיצָה", "הוּא", "אָסוּר.", "בְּתַשְׁמִישׁ", "הַמִּיטָּה", "לֹא", "כָל", "שֶׁכֵּן.", "תִּפְתָּר", "בְּמָקוֹם", "שֶׁאֵין", "טוֹבְלִין.", "אוֹ", "קוֹדֶם", "שֶׁהִתְקִין", "עֶזְרָא", "טְבִילָה", "לְבַעֲלֵי", "קֶרִיִּין.", "רִבִּי", "יַעֲקֹב", "בַּר", "אַחָא", "רִבִּי", "יָיסָא", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֵין", "קֶרִי", "אֶלָּא", "מִתַּשְׁמִישׁ", "הַמִּטָּה.", "רַב", "הוּנָא", "אָמַר.", "אֲפִילוּ", "רָאָה", "עַצְמוֹ", "נִיאוֹת", "תוֹךְ", "חֲלוֹם.", "הֲווּ", "בְּעַיָין", "מֵימַר.", "וּבִלְבַד", "הָאִשָּׁה.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵא", "תְּרַוֵויהוֹן", "אָמְרִין.", "אֲפִילוּ", "מִדָּבָר", "אַחֵר.", "וְהָא", "תַנִּינָן.", "יוֹם", "הַכִּיפּוּרִים", "אָסוּר", "בַּאֲכִילָה", "וּבִשְׁתִיָיה", "וּבִרְחִיצָה", "וּבְסִיכָה", "וּבִנְעִילַת", "הַסַּנְדָּל", "וּבְתַשְׁמִישׁ", "הַמִּטָּה.", "וְתַנֵּי", "עֲלָהּ.", "בַּעֲלֵי", "קֶרִיִין", "טוֹבְלִין", "כְדַרְכָּן", "בְּצִנְעָה", "בְיוֹם", "הַכִּיפּוּרִים.", "לֵית", "הָדָא", "פְלִיגָא", "אַדְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "אֵין", "קֶרִי", "אֶלָּא", "מִתַּשְׁמִישׁ", "הַמִּטָּה.", "פָּתַר", "לָהּ.", "בְּשֶׁשִּׁימֵּשּׁ", "מִטָּתוֹ", "מִבְּעוֹד", "יוֹם", "וְשָׁכַח", "וְלֹא", "טָבַל.", "וְהָא", "תַנֵּי.", "מַעֲשֶׂה", "בְרִבִּי", "יוֹסִי", "בַּר", "חֲלַפְתָּא", "שֶׁרָאוּ", "אוֹתוֹ", "טוֹבֵל", "בְּצִנְעָה", "בְיוֹם", "הַכִּיפּוּרִים.", "אִית", "לָךְ", "למֵימַר", "בְּאוֹתוֹ", "הַגּוּף", "הַקָּדוֹשׁ", "בְּשׁוֹכֵחַ.]"]

def participant (p : Person) : Bool :=
  if p = «ezra» then decide ((attribution10.drop 19).take 1 = ["עֶזְרָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution10.drop 23).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אַחָא"]) else
  if p = «rabbi-assi» then decide ((attribution10.drop 27).take 2 = ["רִבִּי", "יָיסָא"]) else
  if p = «rabbi-yonah» then decide ((attribution10.drop 53).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 55).take 2 = ["וְרִבִּי", "יוֹסֵא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution10.drop 113).take 4 = ["בְרִבִּי", "יוֹסִי", "בַּר", "חֲלַפְתָּא"]) else
  false

theorem whyTheExampleMatters (previous : Prop) (forgot : Prop) (dream : Prop) (needed : Prop) : (participant «ezra» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (wide «rav-huna» previous forgot dream needed ∧ ¬narrow «rabbi-yehoshua-b-levi» previous forgot needed ↔ needed ∧ dream ∧ (¬previous ∨ ¬forgot)) := by
  refine ⟨by decide, ?_⟩
  unfold narrow wide at *
  grind

theorem forgottenPremise (previous : Prop) (forgot : Prop) (dream : Prop) (needed : Prop) : (participant «ezra» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (¬forgot → needed → ¬narrow «rabbi-yehoshua-b-levi» previous forgot needed ∧ (wide «rav-huna» previous forgot dream needed ↔ dream)) := by
  refine ⟨by decide, ?_⟩
  unfold narrow wide at *
  grind

end Talmud.ImmersionObjectionReading
