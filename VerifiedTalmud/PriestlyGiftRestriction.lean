import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:1:6. Rabbi Jonah transmits the priestly-giving requirement and the discussion limits the competing derivation.
MODEL: Compare a universal requirement of priestly suitability with restricting it to items that must actually be delivered. Hold sanctifiability fixed as a separate test.
-/
namespace Talmud.PriestlyGiftRestriction
open Catalog

def test (v : Person) (s g d : Prop) := v=«rabbi-yonah» ∧ (s ∧ (d → g))

def attribution6 : List String := ["הָדָא", "אָמְרָה", "טְהוֹרָה", "בִטְהוֹרִין", "אֲבָל", "טְהוֹרָה", "בִטְמֵאִין", "הָדָא", "הִיא", "דְתַנִּינָן", "אִם", "טְמֵאִין", "הָיוּ", "אוֹתָן", "חוּלִין.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "נִיחָא", "דְּאָמַר", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "חִזְקִיָּה", "וְרִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "יַנַּאי", "וּנְתַתֶּם", "מִמֶּנּוּ", "אֶת", "תְּרוּמַת", "יי", "לְאַהֲרֹן", "הַכֹּהֵן", "עֲשֵׂה", "שֶׁיִּנָּתֵן", "לְאַהֲרֹן", "בִּכְהוּנָתוֹ.", "עַל", "דַּעְתֵּיהּ", "דְּכַהֲנָא", "דוּ", "אָמַר", "טוֹל", "מִן", "הַמְּקוּדָּשׁ", "שֶׁבּוֹ", "וֶאֱמוֹר", "אַף", "הָכָא", "טוֹל", "מִן", "הַמְּקוּדָּשׁ", "שֶׁבּוֹ.", "וְאַף", "עַל", "גַּב", "דְּכַהֲנָא", "אָמַר", "תַּמָּן", "טוֹל", "מִן", "הַמְּקוּדַּשׁ", "שֶׁבּוֹ", "מוֹדֵי", "וּבִלְבַד", "בְּדָבָר", "שֶׁהוּא", "זָקוּק", "לִיתְנוֹ", "לַכֹּהֵן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 21).take 3 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  if p = «hizkiyah-b-hiyya» then decide ((attribution6.drop 23).take 2 = ["בְשֵׁם", "חִזְקִיָּה"]) else
  if p = «rabbi-yannai» then decide ((attribution6.drop 28).take 2 = ["רִבִּי", "יַנַּאי"]) else
  if p = «aaron» then decide ((attribution6.drop 35).take 2 = ["לְאַהֲרֹן", "הַכֹּהֵן"]) else
  if p = «kahana-priestly-gift» then decide ((attribution6.drop 43).take 2 = ["דְּכַהֲנָא", "דוּ"]) else
  false

theorem criterion (s g d : Prop) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «aaron» = true ∧
     participant «kahana-priestly-gift» = true) ∧
    (test «rabbi-yonah» s g d ∧ ¬test «rabbi-yonah» s g True ↔ s ∧ ¬g ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s g : Prop) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «aaron» = true ∧
     participant «kahana-priestly-gift» = true) ∧
    ((test «rabbi-yonah» s g False ↔ test «rabbi-yonah» s g True) ↔ (s → g)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PriestlyGiftRestriction
