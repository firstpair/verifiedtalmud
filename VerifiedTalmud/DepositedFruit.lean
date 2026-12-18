import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DepositedFruit
open Catalog
set_option autoImplicit false

def sale (p : Person) (d s l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∧ s ∧ ¬l)

def attribution2 : List String := ["הלכה:", "הֶחָכָם", "שֶׁאָסַר", "אֶת", "הָאִשָּׁה", "בְּנֶדֶר", "עַל", "בַּעֲלָהּ", "כול׳.", "הֶחָכָם", "שֶׁאָסַר", "אֶת", "הָאִשָּׁה", "בְּנֶדֶר", "עַל", "בַּעֲלָהּ", "הֲרֵי", "זֶה", "לֹא", "יִשָּׂאֶנָּה.", "אוֹמֵר", "אֲנִי.", "לְכָךְ", "מִתְכַּוֵּין", "מִתְּחִילָּה.", "מֵיאֵנָה", "אוֹ", "שֶׁחָלְצָה", "בְּפָנָיו", "יִשָּׂאֶינָּה", "מִפְּנֵי", "שֶׁהוּא", "בֵּית", "דִּין.", "שֶׁאֵין", "שְׁנַיִם", "מְצוּיִין", "לַחֲטוֹא", "מִפְּנֵי", "אֶחָד.", "תַּמָּן", "תַּנִינָן.", "הַמַּפְקִיד", "פֵּירוֹת", "אֵצֶל", "חֲבֵירוֹ", "אֲפִילוּ", "הֵן", "אוֹבְדִין", "לֹא", "יִגַּע", "בָּהֶן.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "יִמְכּוֹר", "בִּפְנֵי", "בֵית", "דִּין", "מִפְּנֵי", "הָשֵׁב", "אֲבֵידָה", "לַבְּעָלִים.", "אָמַר", "[רִבִּי]", "אַבָּא", "בַּר", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "מַה", "יְהֵא", "בְדָמִים.", "רַב", "יְהוּדָה", "אָמַר.", "מַחֲלוֹקֶת", "רִבִּי", "עֲקִיבָה", "וְרִבִּי", "טַרְפוֹן.", "תְּנַיי", "בֵּית", "דִּין.", "לֹא", "יִקְחוּ.", "רִבִּי", "עֲקִיבָה", "אָמַר.", "רִבִּי", "חִיָיה", "בֵּירִבִּי", "שַׁבָּתַי", "מַקְשֶׁי.", "הָכָא", "אַתְּ", "אָמַר", "מֵיאֵנָה", "אוֹ", "שֶׁחָלְצָה", "בְּפָנָיו", "יִשָּׂאֶינָּה", "מִפְּנֵי", "שֶׁהוּא", "בֵּית", "דִּין.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תַּמָּן", "הַמִּקָּח", "דַּרְכּוֹ", "לְהִשְׁתַּלֵּשׁ.", "בְּרַם", "הָכָא", "אֵין", "שְׁנַיִם", "מְצוּיִין", "לַחֲטוֹא", "מִפְּנֵי", "אֶחָד."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution2.drop 52).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-abba-b-yaakov» then decide ((attribution2.drop 66).take 4 = ["[רִבִּי]", "אַבָּא", "בַּר", "יַעֲקֹב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 81).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rabbi-akiva» then decide ((attribution2.drop 84).take 3 = ["מַחֲלוֹקֶת", "רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-tarfon» then decide ((attribution2.drop 87).take 2 = ["וְרִבִּי", "טַרְפוֹן."]) else
  if p = «rebbi-hiyya-b-rebbi-sabbatai» then decide ((attribution2.drop 97).take 4 = ["רִבִּי", "חִיָיה", "בֵּירִבִּי", "שַׁבָּתַי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 118).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem buy (d s : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-abba-b-yaakov» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rebbi-hiyya-b-rebbi-sabbatai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬sale «rabbi-yochanan-b-napacha» d s True ∧ (sale «rabbi-yochanan-b-napacha» d s False ↔ d ∧ s)) := by
  refine ⟨by decide, ?_⟩
  unfold sale at *
  grind

theorem oversight (d l : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-abba-b-yaakov» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rebbi-hiyya-b-rebbi-sabbatai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((sale «rabbi-yochanan-b-napacha» d True l ∧ ¬sale «rabbi-yochanan-b-napacha» d False l) ↔ d ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  unfold sale at *
  grind

end Talmud.DepositedFruit
