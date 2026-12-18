import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MinorChallenge
open Catalog
set_option autoImplicit false

def claim (p : Person) (m b : Prop) := p=«rabbi-shimon-b-lakish» ∧ (m → ¬b)

def attribution7 : List String := ["רִבִּי", "אָחָא", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "זֹאת", "אוֹמֶרֶת", "שֶׁאֵין", "קְטַנָּה", "יוֹלֶדֶת.", "דִּלֹא", "כֵן", "תַּמְתִּין", "עַד", "שֶׁתַּגְדִיל", "וּתְמֵאֵן", "בְּבַעֲלָהּ", "וְתַתִּיר", "צָרָתָהּ", "לְחַתְנָהּ.", "כַּלָּתוֹ", "שֶׁל", "רִבִּי", "יִשְׁמָעֵאל", "מֵיאֵנָה", "וּבְנָהּ", "עַל", "כְּתֵיפָהּ.", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "רִבִּי", "יוּדָה", "וְרִבִּי", "שִׁמְעוֹן", "וְרִבִּי", "יִשְׁמָעֵאל", "אָמְרוּ", "דָבָר", "אֶחָד.", "תַּנֵּי.", "עַד", "אֵימָתַי", "הַבַּת", "מְמֵאֶנֶת.", "עַד", "שֶׁתָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "עַד", "שֶׁיַּרְבֶּה", "הַשָּׁחוֹר.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "עַד", "שֶׁתִּתְפַּשֵּׁט", "הַכַּף.", "רִבִּי", "זְעוּרָא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "עַד", "שֶׁתִּתְפַּשֵּׁט", "הַכַּף", "וִיהֵא", "הַשָּׁחוֹר", "רָבָה", "עַל", "הַלָּבָן."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution7.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 2).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution7.drop 25).take 3 = ["שֶׁל", "רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution7.drop 32).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-abahu» then decide ((attribution7.drop 35).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution7.drop 58).take 3 = ["רִבִּי", "יוּדָה", "אוֹמֵר."]) else
  if p = «shimon-bar-yochai» then decide ((attribution7.drop 64).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר."]) else
  if p = «rabbi-meir» then decide ((attribution7.drop 56).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rav-zera» then decide ((attribution7.drop 70).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  if p = «rabbi-chiyya» then decide ((attribution7.drop 72).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem challenge (m b : Prop) (h : claim «rabbi-shimon-b-lakish» m b) (x : b) : (participant «rav-aha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (¬m ∧ ¬claim «rabbi-shimon-b-lakish» True b) := by
  refine ⟨by decide, ?_⟩
  unfold claim at *
  grind

theorem bridge (m b : Prop) (x : claim «rabbi-shimon-b-lakish» m b) (y : b) (r : Prop) (z : r) : (participant «rav-aha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (¬(r → m) ∧ ¬(b → m)) := by
  refine ⟨by decide, ?_⟩
  unfold claim at *
  grind

end Talmud.MinorChallenge
