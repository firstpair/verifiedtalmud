import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReleaseIntent
open Catalog
set_option autoImplicit false

def intent (p : Person) (a b v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v → a ∧ b)

def attribution7 : List String := ["תַּנֵּי.", "חֲלִיצָה", "מוּטְעֵת", "כְּשֵׁירָה.", "אֵי", "זוֹ", "הִיא", "חֲלִיצָה", "מוּטְעֵת.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "כָּל", "שֶׁאוֹמְרִים", "לוֹ.", "חֲלוֹץ.", "וְהִיא", "נִיתֶּרֶת", "לָךְ", "לְאַחַר", "זְמָן.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "אֶמֶשׁ", "הָיִיתִי", "יוֹשֵׁב", "וְשׁוֹנֶה.", "הוּא", "מִתְכַּוֵּין", "וְהִיא", "אֵינָהּ", "מִתְכַּוֶונֶת.", "הִיא", "מִתְכַּוֶונֶת", "וְהוּא", "אֵינוֹ", "מִתְכַּוֵּין.", "לְעוֹלָם", "חֲלִיצָתָהּ", "פְּסוּלָה", "עַד", "שֶׁיְּהוּ", "שְׁנֵיהֶן", "מִתְכַּוְונִין.", "אֵי", "זוֹ", "הִיא", "חֲלִיצָה", "מוּטְעֵת.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן.", "כָּל", "שֶׁאוֹמְרִים", "לוֹ.", "חֲלוֹץ.", "וְהִיא", "נוֹתֶנֶת", "לָךְ", "מֵאָה", "מָנֶה.", "אָמַר", "רִבִּי", "מָנָא.", "אִם", "אָמַר.", "עַל", "מְנָת.", "נוֹתֶנֶת.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "הוּנָא", "וַעֲבַד", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "כַּד", "שָׁמַע", "דְּרִבִּי", "יוֹחָנָן", "פְּלַג", "חָזַר", "וְכָפָה", "וְחָלַץ", "לָהּ", "זְמָן", "תִּינְיָינוּת.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "חִיָיה", "בַּר", "וָוא", "וְאָמַר", "לֵהּ.", "בְּנִי.", "הָאִשָּׁה", "הַזֹּאת", "אֵינָהּ", "רוֹצָה", "לְהִינָּשֵׂא", "לוֹ", "דֶרֶךְ", "יִיבּוּם", "אֶלָּא", "חֲלוֹץ", "לָהּ.", "עֲקוֹר", "זִיקָּתָךְ", "מִמֶּנָּה.", "וְהִיא", "נִישֵּׂאת", "לָךְ", "דֶּרֶךְ", "נִישּׂוּאִין.", "מִן", "דְּחָלַץ", "לָהּ", "אָמַר", "לֵיהּ.", "אִין", "אֲתֵי", "מֹשֶׁה", "וּשְׁמוּאֵל", "לָא", "שָׁרֵיי", "לָהּ.", "וְקָרָא", "עָלוֹי", "חֲכָמִים", "הֵמָּה", "לְהָרַע", "וּלְהֵיטִיב", "לֹא", "יָדָעוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution7.drop 9).take 5 = ["אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «mana-release-condition» then decide ((attribution7.drop 66).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rebbi-huna» then decide ((attribution7.drop 76).take 2 = ["רִבִּי", "הוּנָא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution7.drop 97).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "וָוא"]) else
  if p = «moses» then decide ((attribution7.drop 130).take 1 = ["מֹשֶׁה"]) else
  if p = «samuel-(prophet)» then decide ((attribution7.drop 131).take 1 = ["וּשְׁמוּאֵל"]) else
  false

theorem unilateral (a b : Prop) (x : ¬(a ↔ b)) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «mana-release-condition» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «moses» = true ∧
     participant «samuel-(prophet)» = true) ∧
    (¬intent «rabbi-yochanan-b-napacha» a b True ∧ intent «rabbi-yochanan-b-napacha» a b False) := by
  refine ⟨by decide, ?_⟩
  unfold intent at *
  grind

theorem payment (a b : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «mana-release-condition» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «moses» = true ∧
     participant «samuel-(prophet)» = true) ∧
    ((intent «rabbi-yochanan-b-napacha» a b True ∧ intent «rabbi-yochanan-b-napacha» a b False) ↔ a ∧ b) := by
  refine ⟨by decide, ?_⟩
  unfold intent at *
  grind

end Talmud.ReleaseIntent
