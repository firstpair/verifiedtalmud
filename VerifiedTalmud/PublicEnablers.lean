import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:4:2. Rabbi Ila’s explanation distinguishes the offering itself from enabling materials such as the donated wood and garment.
MODEL: Require public transfer in the two examples. Compare a permissive position on the offering itself with the restricted position.
-/
namespace Talmud.PublicEnablers
open Catalog

def test (v : Person) (t e p : Prop) := v=«rabbi-ila-jerusalem» ∧ (t ∧ (e ∨ p))

def attribution2 : List String := ["הלכה:", "מָה", "רָאָה", "זְמַן", "עֲצֵי", "כֹהֲנִים", "וְהָעָם", "לְהִימָּנוֹת.", "אֶלָּא", "בְשָׁעָה", "שֶׁעָלוּ", "יִשְׂרָאֵל", "מִן", "הַגּוֹלָה", "לֹא", "מָצְאוּ", "עֵצִים", "בַּלִּישְׁכָּה.", "וְעָמְדוּ", "אֵילּוּ", "וְנִתְנַדְּבוּ", "עֵצִים", "מִשֶּׁלְעַצְמָן", "וּמְסָרוּם", "לַצִּיבּוּר", "וְקָרְבוּ", "מֵהֶן", "קָרְבְּנוֹת", "צִיבּוּר.", "וְהִתְנוּ", "עִמָּהֶן", "הַנְּבִיאִים", "שֶׁבֵּינֵיהֶן", "שֶׁאֲפִילוּ", "לִשְׁכָּה", "מְלֵיאָה", "עֵצִים", "[שֶׁיִהְיוּ", "מְבִיאִין", "מֵעַצָמָן.]", "וְעָמְדוּ", "אֵילּוּ", "וְנִתְנַדְּבוּ", "עֵצִים", "מִשֶּׁלְעַצְמָן.", "שֶׁלֹּא", "יְהֵא", "קָרְבָּן", "מִתְקָרֵב", "אֶלָּא", "מִשֶּׁלָּהֶן", "תְּחִילָּה.", "אָמַר", "רִבִּי", "אָחָא.", "דְּרִבִּי", "יוֹסֵה", "הִיא.", "דְּרִבִּי", "יוֹסֵי", "אָמַר.", "אַף", "הָרוֹצֶה", "מִתְנַדֵּב", "שׁוֹמֵר", "חִנָּם.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "אִילָא.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "מַה", "פְלִיגִין.", "בְּגוּפוֹ", "שֶׁלְקָרְבָּן.", "אֲבָל", "בְּמַכְשִׁירֵי", "קָרְבָּן", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהוּא", "מִשְׁתַּנֶּה", "[מִן]", "קָרְבַּן", "יָחִיד", "(מִקָּרְבַּן)", "[לְקָרְבַּן]", "צִיבּוּר.", "תַּנֵּי.", "אִשָּׁה", "שֶׁעָשָׂת", "כֻּתּוֹנֶת", "לִבְנָהּ", "צְרִיכָה", "לִמְסוֹר", "לְצִיבּוּר.", "אָמַר", "רִבִּי", "אָחָא.", "דְּרִבִּי", "יוֹסֵי", "הִיא.", "דְּרִבִּי", "יוֹסֵי", "אָמַר.", "אַף", "הָרוֹצֶה", "מִתְנַדֵּב", "שׁוֹמֵר", "חִנָּם.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "אִילָא.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "מַה", "פְלִיגִין.", "בְּגוּפוֹ", "שֶׁלְקָרְבָּן.", "אֲבָל", "בְּמַכְשִׁירֵי", "קָרְבָּן", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהוּא", "מִשְׁתַּנֶּה", "[מִ]קָּרְבַּן", "יָחִיד", "(מִקָּרְבַּן)", "[לְקָרְבַּן]", "צִיבּוּר.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹסֵי.", "אוֹתָן", "הַיָּמִים", "נוֹהֲגִין", "בָּהֶן", "בִּשְׁעַת", "קָרְבָּן", "וְשֶׁלֹּא", "בִּשְׁעַת", "קָרְבָּן.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "אֵינָן", "נוֹהֲגִין", "אֶלָּא", "בִּשְׁעַת", "קָרְבָּן.", "וְעוֹד", "מִן", "הָדָא", "דְתַנֵּי.", "אָמַר", "רִבִּי", "לְעָזָר", "בֵּירִבִּי", "יוֹסֵי.", "אָנוּ", "הָיִינוּ", "מִבְּנֵי", "סְנָאָה", "בֶן", "בִּנְיָמִן.", "וְחָל", "תִּשְׁעָה", "בְאָב", "לִהְיוֹת", "בַּשַּׁבָּת.", "וְדָחִינוּ", "אוֹתוֹ", "לְמוֹצָאֵי", "שַׁבָּת", "וְהָיוּ", "מִתְעַנִּין", "וְלֹא", "מַשְׁלִימִין."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution2.drop 52).take 5 = ["אָמַר", "רִבִּי", "אָחָא.", "דְּרִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution2.drop 55).take 3 = ["דְּרִבִּי", "יוֹסֵה", "הִיא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 66).take 5 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "אִילָא."]) else
  if p = «rabbi-assi» then decide ((attribution2.drop 114).take 5 = ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "אִילָא."]) else
  if p = «rabbi-elazar-b-yose» then decide ((attribution2.drop 166).take 4 = ["רִבִּי", "לְעָזָר", "בֵּירִבִּי", "יוֹסֵי."]) else
  if p = «senaah-b-benjamin» then decide ((attribution2.drop 172).take 4 = ["מִבְּנֵי", "סְנָאָה", "בֶן", "בִּנְיָמִן."]) else
  false

theorem criterion (t e : Prop) :
    (participant «rav-aha» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-elazar-b-yose» = true ∧
     participant «senaah-b-benjamin» = true) ∧
    (test «rabbi-ila-jerusalem» t e True ∧ ¬test «rabbi-ila-jerusalem» t e False ↔ t ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    (participant «rav-aha» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-elazar-b-yose» = true ∧
     participant «senaah-b-benjamin» = true) ∧
    (test «rabbi-ila-jerusalem» t e True ∧ test «rabbi-ila-jerusalem» t e False ↔ t ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PublicEnablers
