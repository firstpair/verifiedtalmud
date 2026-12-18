import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DerivativeMourning
open Catalog
set_option autoImplicit false

def caseRules (p : Person) (b s q : Prop) := p=«rebbi-hanina-the-brother-of-rebbi-mana» ∧ (¬b ∧ ¬s ∧ q)

def attribution21 : List String := ["עַל", "כָּל", "דָּבָר", "הָאָמוּר", "בַּתּוֹרָה", "כֹּהֵן", "מִיטַּמֵּא", "יִשְׁרָאֵל", "מִתְאַבֵּל.", "הוֹסִיפוּ", "עֲלֵיהֶם", "אָחִיו", "וַאֲחוֹתוֹ", "מֵאִמּוֹ", "וַאֲחוֹתוֹ", "הַנְּשׂוּאָה", "מִתְאַבֵּל", "וְאוֹנֵן", "אֲבָל", "לֹא", "מִיטַּמֵּא.", "אָרוּסָתוֹ", "לֹא", "מִתְאַבֵּל", "וְלֹא", "אוֹנֵן", "וְלֹא", "מִיטַּמֵּא.", "תַּנֵּי.", "כָּל", "שֶׁמִּתְאַבְּלִין", "עָלָיו", "מִתְאַבְּלִין", "עִמּוֹ.", "רַב", "דָּמְכַת", "אַחְתֵּיהּ.", "וּפְקִיד", "לְחִיָיה", "בְּרֵיהּ.", "אֲמַר", "לֵיהּ.", "כַּד", "תִּי", "סְלִיק", "לְגַבִּיי", "הֲוֵי", "שְׁלַח", "סַנְדַּלַךְ.", "רִבִּי", "מָנָא", "הֲווֹן", "בְּנוֹיי", "דְּרִבִּי", "חֲנִינָה", "אָחוֹי", "מֵייתִין.", "אָתוּן", "וּשְׁאָלוּן", "לְרִבִּי", "יוֹסֵי.", "מָהוּ", "לִכְפּוֹת", "אֶת", "הַמִּיטָּה.", "אֲמַר", "לוֹן.", "לֹא", "צָרִיךְ.", "מַהוּ", "לִישָׁן", "עַל", "גַּבֵּי", "מִיטָּה", "כְפוּיָיה.", "אֲמַר", "לוֹן.", "לֹא", "צָרִיךְ.", "מַהוּ", "לִקְרוֹת", "אֶת", "שְׁמַע", "וּלְהִתְפַּלֵּל.", "אֲמַר", "לוֹן.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הֲרֵי", "שֶׁהָיָה", "עָסוּק", "עִם", "הַמֵּת", "בַּקֶּבֶר", "וְהִגִּיעָה", "עוֹנַת", "קִרְיַת", "שְׁמַע.", "פּוֹרֵשׁ", "לִמְקוֹם", "טַהֲרָה", "וְלוֹבֵשׁ", "אֶת", "תְּפִילָּיו", "וְקוֹרֵא", "קִרְיַת", "שְׁמַע", "וּמִתְפַּלֵּל."]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution21.drop 34).take 2 = ["רַב", "דָּמְכַת"]) else
  if p = «rav-hiyya-b-rav» then decide ((attribution21.drop 38).take 2 = ["לְחִיָיה", "בְּרֵיהּ."]) else
  if p = «mana-mourning-count» then decide ((attribution21.drop 49).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution21.drop 59).take 2 = ["לְרִבִּי", "יוֹסֵי."]) else
  false

theorem distinction (b s : Prop) : (participant «rav» = true ∧
     participant «rav-hiyya-b-rav» = true ∧
     participant «mana-mourning-count» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬caseRules «rebbi-hanina-the-brother-of-rebbi-mana» b s b ∧ ¬caseRules «rebbi-hanina-the-brother-of-rebbi-mana» b s s) := by
  refine ⟨by decide, ?_⟩
  unfold caseRules at *
  grind

theorem scope (q : Prop) : (participant «rav» = true ∧
     participant «rav-hiyya-b-rav» = true ∧
     participant «mana-mourning-count» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (caseRules «rebbi-hanina-the-brother-of-rebbi-mana» False False q ↔ q) := by
  refine ⟨by decide, ?_⟩
  unfold caseRules at *
  grind

end Talmud.DerivativeMourning
