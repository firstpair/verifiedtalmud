import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ArkPermission
open Catalog
set_option autoImplicit false

def order (p : Person) (e a x : Prop) := p=«noah» ∧ ((e → ¬a) ∧ (x → a))

def attribution10 : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "רִבִּי", "חָנִין", "בְּשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "נֹחַ", "בִּכְנִיסָתוֹ", "לַתֵּיבָה", "נֶאֶסְרָה", "לוֹ", "תַשְׁמִישׁ", "הַמִּיטָּה.", "מַה", "טַעַם.", "וּבָאתָ", "אֶל", "הַתֵּיבָה", "אַתָּה", "וּבָנֶיךָ", "וְאִשְׁתְּךָ", "וּנְשֵׁי", "בָנֶיךָ", "אִתָּךְ.", "וּבִיצִיאָתוֹ", "הוּתְּרָה", "לוֹ", "תַשְׁמִישׁ", "הַמִּיטָּה.", "מַה", "טַעַם.", "צֵא", "מִן", "הַתֵּיבָה", "אַתָּה", "וְאִשְׁתְּךָ", "וּבָנֶיךָ", "וּנְשֵׁי", "בָנֶיךָ", "אִתָּךְ.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "לְמִשְׁפְּחוֹתֵיהֶם", "יָצְאוּ", "מִן", "הַתֵּבָה.", "עַל", "יְדֵי", "שֶׁשִּׁימְרוּ", "יַחַסֵיהֶן", "זָכוּ", "לְהִינָּצֵל", "מִן", "הַתֵּיבָה.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "דְּתַנִּינָן.", "חַם", "כֶּלֶב", "וְעוֹרֵב", "קִילְקְלוּ", "מַעֲשֵׂיהֶן.", "חַם", "יָצָא", "מְפוּחָם.", "כֶּלֶב", "יָצָא", "מְפוּרְסָם", "בְּתַשְׁמִישׁוֹ.", "עוֹרֵב", "יָצָא", "מְשׁוּנֶּה", "מִן", "הַבִּרְיוֹת.", "אָמַר", "רִבִּי", "אָבוּן.", "כָּתוּב", "בְּחֶסֶר", "וּבְכָפָן", "גַּלְמוּד.", "בְּשָׁעָה", "שֶׁאַתְּ", "רוֹאֶה", "חִסָּרוֹן", "בָּא", "לָעוֹלָם", "עֲשֵׂה", "אִשְׁתְּךָ", "גַּלְמוּדָה.", "אָמַר", "רִבִּי", "לֵוִי.", "כָּתוּב", "וּלְיוֹסֵף", "יוּלָּד", "שְׁנֵי", "בָנִים.", "אֵימָתַי.", "בְּטֶרֶם", "תָּבוֹא", "שְׁנַת", "הָרָעָב.", "תַּנֵּי", "בְשֵׁם", "רִבּי", "יְהוּדָה.", "תְּאֵיבֵי", "בָנִים", "מְשַׁמְּשִׁין", "מִיטּוֹתֵיהֶן.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וּבִלְבַד", "יוֹם", "שְׁטָּבְלָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution10.drop 0).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rebbi-hanin» then decide ((attribution10.drop 4).take 2 = ["רִבִּי", "חָנִין"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution10.drop 7).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution10.drop 47).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «ham» then decide ((attribution10.drop 68).take 2 = ["חַם", "כֶּלֶב"]) else
  if p = «rabbi-abun-jerusalem» then decide ((attribution10.drop 86).take 2 = ["רִבִּי", "אָבוּן."]) else
  if p = «rabbi-levi» then decide ((attribution10.drop 102).take 2 = ["רִבִּי", "לֵוִי."]) else
  if p = «joseph» then decide ((attribution10.drop 105).take 1 = ["וּלְיוֹסֵף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 115).take 3 = ["בְשֵׁם", "רִבּי", "יְהוּדָה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 123).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem transition (e a x : Prop) (h : order «noah» e a x) (q : e ∨ x) : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rebbi-hanin» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «ham» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-levi» = true ∧
     participant «joseph» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((a ↔ x) ∧ ¬(e ∧ x)) := by
  refine ⟨by decide, ?_⟩
  unfold order at *
  grind

theorem constant (a : Prop) : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rebbi-hanin» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «ham» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-levi» = true ∧
     participant «joseph» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬(order «noah» True a False ∧ order «noah» False a True) ∧ order «noah» False a False) := by
  refine ⟨by decide, ?_⟩
  unfold order at *
  grind

end Talmud.ArkPermission
