import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VegetablePairs
open Catalog
set_option autoImplicit false

def bed (p : Person) (v s k : Prop) := p=«rav» ∧ ((v ∨ k → s))

def attribution6 : List String := ["רִבִּי", "יוֹסָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כּוּלְּהוֹן", "זוּגוֹת", "זוּגוֹת.", "מַה", "עַל", "כָּל", "פִּירְקָא", "אִתְאַמָּרַת", "אוֹ", "עַל", "הָדָא", "הִילְכְתָא.", "מִן", "מַה", "דְּאָמַר", "רַב", "חֲמִשָּׁה", "יְרָקוֹת", "שֶׁאָדָם", "יוֹצֵא", "בָּהֶן", "יְדֵי", "חוֹבָתוֹ", "בַפֶּסַח", "כּוּלָּם", "מוּתָּרִין", "לִיזָּרַע", "בַּעֲרוּגָה.", "וְאָמַר", "הָדָא", "דְרַב", "פְּלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "הָדָא", "אָמְרָה", "עַל", "כָּל", "פִּירְקָא", "אִיתְאַמָּרָת.", "רָבָא", "בְשֵׁם", "רַב", "כּוּלְּהוֹן", "זוּגוֹת", "זוּגוֹת.", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרַב", "תַּמָּן", "הוּא", "אָמַר", "כּוּלָּן", "מִין", "אֶחָד.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵין.", "לֹא", "דְּרַב", "אָמַר", "כּוּלָּן", "מִין", "אֶחָד", "לֹא", "אָמַר", "אֶלָּא", "מִינֵי", "יְרָקוֹת", "הֵן", "וְכוּלָּן", "מוּתָּרִין", "לִיזָּרַע", "בַּעֲרוּגָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "יוֹסָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-abba» then decide ((attribution6.drop 46).take 3 = ["רָבָא", "בְשֵׁם", "רַב"]) else
  false

theorem compatibility (v s : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abba» = true) ∧
    ((bed «rav» v s True ∧ bed «rav» v s False) ↔ s) := by
  refine ⟨by decide, ?_⟩
  unfold bed at *
  grind

theorem countermodel (v k : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abba» = true) ∧
    ((bed «rav» v True k ∧ ¬bed «rav» v False k) ↔ v ∨ k) := by
  refine ⟨by decide, ?_⟩
  unfold bed at *
  grind

end Talmud.VegetablePairs
