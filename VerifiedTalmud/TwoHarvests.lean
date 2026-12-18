import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoHarvests
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:8–10,17–18.
MODELING: Hillel’s two reconciliations. Count available days by crop, not two additive eating obligations. Treat the new window as a suffix of the old one only for the explicit offset calculation. The final comparison concerns only the logical partitions proposed in the later discussion. The direction of each partition is left open. -/

def pureCase (reader : Person) (fact declaration : Prop) :=
  reader = «hillel» ∧ fact ∧ declaration

def attribution18 : List String := ["רִבִּי", "סִימוֹן", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְשֵׁם", "בַּר", "פְּדָיָיה.", "מִפְּנֵי", "קִילְקוּל", "פַּיִיסוֹת.", "אָמַר", "רִבִּי", "יוֹסֵה.", "וְהֵן", "שֶׁהִפִּיסוּ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "רִבִּי", "סוֹבַיָיה.", "כָּאן", "בְּנִפְרֶכֶת", "וְכָאן", "בְּשֶׁאֵינָהּ", "נִפְרֶכֶת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "אָמַר.", "כָּאן", "בְּלַחָה", "וְכָאן", "בִּיבֵישָׁה.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה", "אָמַר.", "כָּאן", "בְּיָד", "וְכָאן", "בְּכֶלִי.", "אַתְיָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּבַר", "קַפָּרָא.", "וּדְרִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "כְרִבִּי", "יוֹחָנָן.", "דְּתַנֵּי.", "כָּל", "הַמְקַלְקְלִין", "פְּטוּרִין", "חוּץ", "מִן", "הַמַּבְעִיר", "וְהָעוֹשֶׁה", "חַבּוּרָה.", "בַּר", "קַפָּרָא", "אָמַר.", "אֲפִילוּ", "אֵינוֹ", "צָרִיךְ", "לְדָם.", "אֲפִילוּ", "אֵינוֹ", "צָרִיךְ", "לְאֶפֶר.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "והוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם.", "והוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְאֶפֶר.", "רִבִּי", "אָחָא", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָאן", "וְכָאן", "בְּלַחָה", "אֲנָן", "קַיָימִין.", "וְהוּא", "שֶׁיְּהֵא", "צָרִיךְ", "לְדָם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((attribution18.drop 0).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution18.drop 2).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «bar-pedaiah» then decide ((attribution18.drop 7).take 2 = ["בַּר", "פְּדָיָיה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution18.drop 13).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rebbi-simeon-b-yaqim» then decide ((attribution18.drop 29).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution18.drop 38).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה"]) else
  if p = «bar-kappara» then decide ((attribution18.drop 69).take 2 = ["בַּר", "קַפָּרָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution18.drop 58).take 2 = ["כְרִבִּי", "יוֹחָנָן."]) else
  if p = «rav-aha» then decide ((attribution18.drop 91).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution18.drop 93).take 3 = ["רִבִּי", "חֲנִינָה", "בְשֵׁם"]) else
  false

theorem omission (a b : Prop) :
    (a ∨ b) ∧ ¬ pureCase «hillel» a b ↔ (a ∧ ¬ b) ∨ (b ∧ ¬ a) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [pureCase,ha,hb]

def windows (reader : Person) (start offset finish : Nat) :=
  reader = «hillel» ∧ start + 7 = finish ∧ start+offset+6 = finish

theorem lag (s k t : Nat) :
    windows «hillel» s k t ↔ t = s + 7 ∧ k = 1 := by
  simp only [windows,true_and]
  omega

theorem soleDay {s k t} (h : windows «hillel» s k t) (d : Nat) :
    (s ≤ d ∧ d < t ∧ ¬ (s+k ≤ d ∧ d < t)) ↔ d = s := by
  rw [lag] at h
  omega


def distinction (via source : Person) (property : Nat → Prop) (x y : Nat) :=
  via = «rabbi-shimon-b-lakish» ∧ source = «rebbi-sobaya» ∧
    ¬ (property x ↔ property y)

theorem swapLabels (p : Nat → Prop) (x y : Nat) :
    (participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «bar-pedaiah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (distinction «rabbi-shimon-b-lakish» «rebbi-sobaya» p x y ↔
    distinction «rabbi-shimon-b-lakish» «rebbi-sobaya» (fun i => ¬ p i) x y) := by
  refine ⟨by decide, ?_⟩
  by_cases a : p x <;> by_cases b : p y <;> simp [distinction,a,b]

theorem differentCriteria :
    (participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «bar-pedaiah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (∃ p q : Nat → Prop,
      distinction «rabbi-shimon-b-lakish» «rebbi-sobaya» p 0 1 ∧
      (q 0 ↔ q 1)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun i => i = 0,fun _ => True,by simp [distinction]⟩

end Talmud.TwoHarvests
