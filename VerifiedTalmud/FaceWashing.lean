import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FaceWashing
open Catalog
set_option autoImplicit false

inductive Occasion where | fast | av | atonement
def channel (p : Person) (o : Occasion) (hands cloth : Bool) :=
  p = «rabbi-yehoshua-b-levi» ∧
  match o with
  | .fast => hands = false ∧ cloth = false
  | .av => hands = true ∧ cloth = false
  | .atonement => hands = false ∧ cloth = true

def attribution5 : List String := ["בִּרְחִיצָה.", "זְעוּרָה", "בַּר", "חָמָא", "יוֹסֵי", "בְּרֵיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "בְּתַעֲנִית", "צִיבּוּר", "מַרְחִיץ", "יָדָיו", "וּפָנָיו", "[וְרַגְלָיו]", "כְּדַרְכּוֹ.", "בְּתִשְׁעָה", "בְאַב", "מַרְחִיץ", "יָדָיו", "וּמַעֲבִירָן", "עַל", "פָּנָיו.", "בְּיוֹם", "הַכִּיפּוּרִים", "מַרְחִיץ", "יָדָיו", "וּמְקַנְּחָן", "בְמַפָּה", "וּמַעֲבִיר", "אֶת", "הַמַּפָּה", "עַל", "פָּנָיו.", "רִבִּי", "יוֹנָה", "תָרִי", "מַרְטוּטָה", "וִיהַב", "לָהּ", "תּחוֹת", "כַדָּה.", "וְהַא", "תַנֵּי.", "אֵין", "בֵּין", "תִּשְׁעָה", "בְאַב", "לְתַעֲנִית", "צִיבּוּר", "אֶלָּא", "אִיסּוּר", "מְלָאכָה.", "בְמָקוֹם", "שֶׁנָּהֲגוּ.", "הָיָה", "הוֹלֵךְ", "אֵצֶל", "רַבּוֹ", "אוֹ", "אֵצֶל", "בִּתּוֹ", "וְעָבַר", "בַּיָּם", "אוֹ", "בַנָּהָר", "אֵינוֹ", "חוֹשֵׁשׁ.", "נִיטַּנְּפוּ", "רַגְלָיו", "מַטְבִּילָן", "בַּמַּיִם", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "הוֹרֵי", "רִבִּי", "בָּא", "כָּהֵין", "תַּנָּיָיא.", "הוֹרֵי", "רִבִּי", "אָחָא", "בְּבָא", "מִן", "הַדֶּרֶךְ", "וְהָיוּ", "רַגְלָיו", "קִיהוֹת", "עָלָיו", "שֶׁמּוּתָּר", "לְהַרְחִיצָם", "בַּמַּיִם.", "תַּנֵּי.", "אָבֵל", "וּמְנוּדֶּה", "שֶׁהָיוּ", "מְהַלְּכִין", "בַּדֶּרֶךְ", "מוּתָּרִין", "בִּנְעִילַת", "סַנְדָּל.", "לִכְשֶׁיְּבוֹאוּ", "לָעִיר", "יַחֲלוֹצוּ.", "וְכֵן", "בְּתִשְׁעָה", "בְאַב", "וְכֵן", "בְּתַעֲנִית", "צִיבּוּר."]

def participant (p : Person) : Bool :=
  if p = «rebbi-zeurah-b-hama» then decide ((attribution5.drop 1).take 3 = ["זְעוּרָה", "בַּר", "חָמָא"]) else
  if p = «yose-son-of-joshua-ben-levi» then decide ((attribution5.drop 4).take 6 = ["יוֹסֵי", "בְּרֵיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 40).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-abba» then decide ((attribution5.drop 81).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-aha» then decide ((attribution5.drop 86).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem identify (x y : Occasion) (h c : Bool)
    (a : channel «rabbi-yehoshua-b-levi» x h c)
    (b : channel «rabbi-yehoshua-b-levi» y h c) : (participant «rebbi-zeurah-b-hama» = true ∧
     participant «yose-son-of-joshua-ben-levi» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-aha» = true) ∧
    (x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> simp [channel] at * <;> grind

theorem missing_cloth (x : Occasion)
    (a : channel «rabbi-yehoshua-b-levi» x false false) :
    (participant «rebbi-zeurah-b-hama» = true ∧
     participant «yose-son-of-joshua-ben-levi» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-aha» = true) ∧
    (x ≠ .atonement ∧ x ≠ .av) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [channel] at *

end Talmud.FaceWashing
