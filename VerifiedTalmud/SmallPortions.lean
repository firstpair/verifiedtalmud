import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SmallPortions
open Catalog
set_option autoImplicit false

def washing (p : Person) (d t : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (¬(d ∧ t))

def attribution5 : List String := ["בִּרְחִיצָה.", "רִבִּי", "זְעוּרָה", "בַּר", "חָמָא", "[רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָא]", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "בְּתַעֲנִית", "צִיבּוּר", "מַרְחִיץ", "פָּנָיו", "יָדָיו", "וְרַגְלָיו", "כְּדַרְכּוֹ.", "בְּתִשְׁעָה", "בְאַב", "מַרְחִיץ", "יָדָיו", "וּמַעֲבִירָן", "עַל", "פָּנָיו.", "בָּיוֹם", "הַכִּיפּוּרִים", "מַרְחִיץ", "יָדָיו", "וּמְקַנְּחָן", "בְמַפָּה", "וּמַעֲבִיר", "אֶת", "הַמַּפָּה", "עַל", "פָּנָיו.", "רִבִּי", "יוֹנָה", "תָרִי", "מַרְטוּטָה", "וִיהַב", "לָהּ", "תּוּתֵי", "כַדָּה.", "וְהַא", "תַנֵּי.", "אֵין", "בֵּין", "תִּשְׁעָה", "בְאַב", "לְתַעֲנִית", "צִיבּוּר", "אֶלָּא", "אִיסּוּר", "מְלָאכָה", "בְמָקוֹם", "שֶׁנָּהֲגוּ.", "הָיָה", "הוֹלֵךְ", "אֵצֶל", "רַבּוֹ", "אֵצֶל", "בִּתּוֹ", "וְעָבַר", "בַּיָּם", "אוֹ", "בַנָּהָר", "אֵינוֹ", "חוֹשֵׁשׁ.", "נִיטַּנְּפוּ", "רַגְלָיו", "מַטְבִּילָן", "בַּמַּיִם", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "הוֹרֵי", "רִבִּי", "בָּא", "כָּהֵן", "תַּנָּיָיא.", "הוֹרֵי", "רִבִּי", "אָחָא.", "בְּבָא", "מִן", "הַדֶּרֶךְ", "וְהָיוּ", "רַגְלָיו", "קִיהוֹת", "עָלָיו.", "שֶׁמּוּתָּר", "לְהַרְחִיצָם", "בַּמַּיִם.", "תַּנֵּי.", "אָבֵל", "וּמְנוּדֶּה", "שֶׁהָיוּ", "מְהַלְּכִין", "בַּדֶּרֶךְ", "מוּתָּרִין", "בִּנְעִילַת", "הַסַּנְדָּל.", "לִכְשֶׁיָּבוֹאוּ", "בָעִיר", "יַחֲלוֹצוּ.", "וְכֵן", "בְּתִשְׁעָה", "בְאַב", "וְכֵן", "בְּתַעֲנִית", "צִיבּוּר."]

def participant (p : Person) : Bool :=
  if p = «rebbi-zeurah-b-hama» then decide ((attribution5.drop 1).take 4 = ["רִבִּי", "זְעוּרָה", "בַּר", "חָמָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution5.drop 5).take 4 = ["[רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָא]"]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 39).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-abba» then decide ((attribution5.drop 79).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-aha» then decide ((attribution5.drop 84).take 2 = ["רִבִּי", "אָחָא."]) else
  false

theorem methods (d t : Prop) (x : washing «rabbi-yehoshua-b-levi» d t) (y : d ∨ t) : (participant «rebbi-zeurah-b-hama» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-aha» = true) ∧
    ((d ↔ ¬t) ∧ (¬d ↔ t)) := by
  refine ⟨by decide, ?_⟩
  unfold washing at *
  grind

theorem middle (d t : Prop) (x : washing «rabbi-yehoshua-b-levi» d t) : (participant «rebbi-zeurah-b-hama» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-aha» = true) ∧
    ((¬(d ↔ ¬t) ↔ ¬d ∧ ¬t) ∧ washing «rabbi-yehoshua-b-levi» False False) := by
  refine ⟨by decide, ?_⟩
  unfold washing at *
  grind

end Talmud.SmallPortions
