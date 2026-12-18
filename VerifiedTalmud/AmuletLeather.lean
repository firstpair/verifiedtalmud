import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AmuletLeather
open Catalog
set_option autoImplicit false

def utensil (u t f : Prop) := ((f ↔ ¬u ∧ ¬t))

def attribution5 : List String := ["עוֹר", "שֶׁעִיבְּדוֹ", "לְשֵׁם", "קַמֵּיעַ", "מוּתָּר", "לִכְתוֹב", "עָלָיו", "מְזוּזָּה.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹסֵר.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הֲוִינָן", "סָבְרִין", "מֵימַר.", "מַה", "פְלִיגִין.", "לְהֶדְיוֹט.", "הָא", "לַגְּבוֹהַּ", "לֹא.", "מִן", "מַה", "דְתַנֵּי.", "אַבְנֵי", "קוֹדֶשׁ", "צָרִיךְ", "שֶׁתְּהֵא", "חֲצִיבָתָן", "בַּקּוֹדֶשׁ", "וּבַקּוֹדֶשׁ", "יֵחְצָבוּ.", "בִּגְדֵי", "קוֹדֶשׁ", "צָרִיךְ", "שֶׁתְּהֵא", "אֲרִיגָתְן", "בַּקּוֹדֶשׁ", "וּבַקּוֹדֶשׁ", "יֵאֶרְגּוּ.", "וְאָמַר", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יָסָא.", "בְּמַחֲלוֹקֶת", "הִיא.", "הָדָא", "אָמְרָה.", "אַף", "לַגָּבוֹהַּ", "פְּלִיגִין.", "דְּתַנֵּי.", "הָעוֹשֶׁה", "כְלִי", "לַגָּבוֹהַּ.", "עַד", "שֶׁלֹּא", "נִשְׁתַּמֵּשׁ", "בּוֹ", "גָבוֹהַּ", "מוּתָּר", "לְהִשְׁתַּמֵּשׁ", "בּוֹ", "הֶדְיוֹט.", "מִשֶׁנִּשְׁתַּמֵּשׁ", "בּוֹ", "גָבוֹהַּ", "אָסוּר", "לְהִשְׁתַּמֵּשׁ", "בּוֹ", "הֶדְיוֹט.", "וְהָא", "תַנֵּי.", "הָעוֹשֶׁה", "כְלִי", "לַגָּבוֹהַּ", "אַל", "יִשְׁתַּמֵּשׁ", "בּוֹ", "הֶדְיוֹט.", "רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יָסָא.", "כְּמַחֲלוֹקֶת.", "דְּתַנֵּי.", "הָעוֹשֶׁה", "כְלִי", "לְהֶדְיוֹט.", "עַד", "שֶׁלֹּא", "נִשְׁתַּמֵּשׁ", "בּוֹ", "הֶדְיוֹט", "מוּתָּר", "לְהִשְׁתַּמֵּשׁ", "בּוֹ", "גָבוֹהַּ.", "מִשֶׁנִּשְׁתַּמֵּשׁ", "בּוֹ", "הֶדְיוֹט", "אָסוּר", "לְהִשְׁתַּמֵּשׁ", "בּוֹ", "גָבוֹהַּ.", "וְהָא", "תַנֵּי.", "הָעוֹשֶׁה", "כְלִי", "לַהֶדְיוֹט.", "אַל", "יִשְׁתַּמֵּשׁ", "בּוֹ", "גָּבוֹהַּ.", "רִבִּי", "חוּנָה", "בְשֵׁם", "רַבָּנִן", "דְּתַמָּן.", "תִּיפְתָּר", "שֶׁבָּא", "מִתְּרוּמַת", "הַלִּישְׁכָּה.", "וְלֵית", "שְׁמַע", "מִינָּהּ", "כְּלוּם."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution5.drop 8).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 14).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution5.drop 45).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «hanania-reporting-yasa» then decide ((attribution5.drop 86).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rabbi-assi» then decide ((attribution5.drop 86).take 5 = ["רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יָסָא."]) else
  if p = «rebbi-huna» then decide ((attribution5.drop 121).take 2 = ["רִבִּי", "חוּנָה"]) else
  false

theorem difference (u t : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «hanania-reporting-yasa» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rebbi-huna» = true) ∧
    ((utensil u t True ∧ ¬utensil True t True) ↔ ¬u ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold utensil at *
  grind

theorem alternatives (u t : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «hanania-reporting-yasa» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rebbi-huna» = true) ∧
    ((utensil u t False ∧ utensil (¬u) t False) ↔ t) := by
  refine ⟨by decide, ?_⟩
  unfold utensil at *
  grind

end Talmud.AmuletLeather
