import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:5:5. Rabbi Yose uses disqualification of offspring and Rabban Shimon ben Gamliel tests eligibility of the daughter.
MODEL: Compare the opening formulations alone using a positive flag for permission regarding the daughter. Leave later parenthetical variants and objections open.
-/
namespace Talmud.DescendantVsDaughter
open Catalog

def test (v : Person) (d p : Prop) := v=«rabbi-yose-b-chalafta» ∧ d ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ ¬p

def attribution5 : List String := ["אִם", "אֵינָן", "רְאוּיִין", "לָבוֹא", "בְיִשְׂרָאֵל", "הֲרֵי", "אֵילּוּ", "פְסֻלִין.", "וְאֵילּוּ", "הֵן.", "בֵּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "גֵּר", "עֲמוֹנִי", "וּמוֹאָבִי", "וּמִצְרִי", "וְעֶבֶד", "וּמַמְזֵר", "חָלָל", "נָתִין", "כּוּתִי", "וְגוֹי", "שֶׁבָּאוּ", "עַל", "בַּת", "יִשְׂרָאֵל", "עַל", "בַּת", "כֹּהֵן", "עַל", "בַּת", "לֵוִי", "פְּסוּלָה", "מִן", "הַכְּהוּנָּה.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "כָּל", "שֶׁזַּרְעוֹ", "פָּסוּל", "בִּיאָתוֹ", "פוֹסֵלֶת.", "כָּל", "שֶׁאֵין", "זַרְעוֹ", "פָּסוּל", "אֵין", "בִּיאָתוֹ", "פוֹסֵלֶת.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "כַּל", "שֶׁאַתְּ", "מוּתָּר", "בְּבִתּוֹ", "מוּתָּר", "בְּאַלְמָנָתוֹ.", "וְכָל", "שֶׁאֵין", "אַתְּ", "מוּתָּר", "בְּבִתּוֹ", "אֵין", "אַתְּ", "מוּתָּר", "בְּאַלְמָנָתוֹ.", "וּמַה", "בֵּינֵיהוֹן.", "רִבִּי", "יוֹחָנָן", "אוֹמֵר.", "גֵּר", "עֲמוֹנִי", "וּמוֹאָבִי", "בֵּינֵיהוֹן.", "מָאן", "דְּאָמַר.", "כָּל", "שֶׁזַּרְעוֹ", "פָּסוּל", "בִּיאָתוֹ", "פוֹסֵלֶת.", "זֶה", "הוֹאִיל", "וְזַרְעוֹ", "פָּסוּל", "בִּיאָתוֹ", "פוֹסֵלֶת.", "מָאן", "דְּאָמַר.", "כַּל", "שֶׁאַתְּ", "מוּתָּר", "בְּבִתּוֹ", "(אֵין)", "אַתְּ", "מוּתָּר", "בְּאַלְמָנָתוֹ.", "וְזֶה", "הוֹאִיל", "וְ(אֵין)", "אַתְּ", "מוּתָּר", "בְּבִתּוֹ", "(אֵין)", "אַתְּ", "מוּתָּר", "בְּאַלְמָנָתוֹ.", "דִּבְרֵי", "חֲכָמִים.", "רִבִּי", "יִרְמְיָה", "בְשֵּׁם", "[רַבָּנִן]", "רִבִּי", "בָּא", "תְּרֵיהוֹן", "אָמְרִין.", "בַּ[ת]", "גֵּר", "עֲמוֹנִי", "וּמוֹאָבִי", "וּבַת", "דּוֹר", "שֵׁינִי", "מִצְרִי", "אַף", "עַל", "פִּי", "שֶׁאַתְּ", "מוּתָּר", "בְּבִתּוֹ", "אַתְּ", "אָסוּר", "בְּאַלְמָנָתוֹ.", "רִבִּי", "זַכַּיי", "רִבִּי", "אֲלֶכְסַנְדְּרִיה", "מִשְׁלַח", "שְּׁאוֹל.", "בַּת", "גֵּר", "עֲמוֹנִי", "וּבַת", "דּוֹר", "שֵּׁינִי", "שֶׁל", "מִצְרִי.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵה.", "לֹא", "שְׁמִיעַ", "לְהַהוּא", "דָמַר", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רַבָּנִין", "וְרִבִּי", "בָּא", "תְּרֵיהוֹן", "אָמְרִין.", "בַּת", "גֵּר", "עֲמוֹנִי", "וּבַת", "דּוֹר", "שֵׁינִי", "שֶׁלַּמִּצְרִי", "אַף", "עַל", "פִּי", "שֶׁאַתְּ", "מוּתָּר", "בְּבִתּוֹ", "אַתְּ", "אָסוּר", "בְּאַלְמָנָתוֹ.", "וְכָל", "שֶׁזַּרְעוֹ", "פָּסוּל", "בִּיאָתוֹ", "פְּסוּלָה.", "לֹא", "כֵן", "צְרִיכָה", "בְּשֶׁהָיְתָה", "אִמָּהּ", "מִיִּשְׂרָאֵל.", "שֶׁלֹּא", "תֹאמַר.", "כְּשֵׁם", "שֶׁנִּתְחַלְלָה", "אִמָּהּ", "כָּךְ", "נִתְחַלְלָה", "בִתַּהּ.", "וְעוֹד", "מִן", "הָדָא", "דְאָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "פְּלִיגִין", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "בַּת", "גֵּר", "עֲמוֹנִי", "וּבַת", "דּוֹר", "הַשֵּׁינִי", "מִצְרִי.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "כְּשֵׁירוֹת.", "רֵישׁ", "לָקִישׁ", "אָמַר", "פְּסוּלוֹת.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אָמַר.", "בִּזְקֵינוֹת", "פְּלִיגִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "כְּשֵׁירוֹת.", "רֵישׁ", "לָקִישׁ", "אָמַר", "פְּסוּלוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 75).take 3 = ["רִבִּי", "יוֹחָנָן", "אוֹמֵר."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 117).take 4 = ["רִבִּי", "יִרְמְיָה", "בְשֵּׁם", "[רַבָּנִן]"]) else
  if p = «rabbi-abba» then decide ((attribution5.drop 120).take 4 = ["[רַבָּנִן]", "רִבִּי", "בָּא", "תְּרֵיהוֹן"]) else
  if p = «rabbi-zakkai» then decide ((attribution5.drop 142).take 2 = ["רִבִּי", "זַכַּיי"]) else
  if p = «rabbi-alexandri» then decide ((attribution5.drop 144).take 2 = ["רִבִּי", "אֲלֶכְסַנְדְּרִיה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 156).take 4 = ["אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵה."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution5.drop 211).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 218).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 237).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem criterion (d p : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-zakkai» = true ∧
     participant «rabbi-alexandri» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «rabbi-yose-b-chalafta» d p ∧ ¬test «rabban-shimon-b-gamliel-(ii)» d p ↔ d ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d p : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-zakkai» = true ∧
     participant «rabbi-alexandri» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((test «rabbi-yose-b-chalafta» d p ↔ test «rabban-shimon-b-gamliel-(ii)» d p) ↔ (d ↔ ¬p)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.DescendantVsDaughter
