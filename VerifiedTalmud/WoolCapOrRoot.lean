import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WoolCapOrRoot
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:4.
MODELING: Contrast Yehuda's wool cap reading with the root reading. Assume mutually exclusive referents and test the inference about amulets only if the root is identified as an amulet. -/

def cap (p : Person) (wool : Prop) (root : Prop) := p=«rav-yehudah-b-yechezkel» ∧ wool ∧ ¬root

def alternative (wool : Prop) (root : Prop) := root ∧ ¬wool

def basis (root : Prop) (amulet : Prop) := root ∧ amulet

def attribution4 : List String := ["אֵין", "הָרְחֵלִים", "יוֹצְאוֹת", "חֲנוּנוֹת.", "רַב", "יְהוּדָה", "אָמַר.", "כִּיפָּה", "שֶׁלְּצֶמֶר.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "עִיקָּר", "הוּא", "וּשְׁמֵיהּ", "יַחְנוּנָה.", "רִבִּי", "זְעִירָא", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "לֵית", "הָדָא", "אָמְרָה", "שֶׁאָסוּר", "לִבְהֵמַה", "לָצֵאת", "בְּקַמֵיעַ", "מוּמְחֶה.", "אֲמַר", "לֵיהּ.", "אִין", "בַּבְלַיָיה", "דְקַמְתָּה", "עֲלֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution4.drop 9).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution4.drop 12).take 4 = ["רִבִּי", "חָמָא", "בַּר", "חֲנִינָה."]) else
  if p = «rav-zera» then decide ((attribution4.drop 20).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 24).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem noInferenceOnCapReading (wool : Prop) (root : Prop) (amulet : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabbi-hama-b-r-hanina» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (cap «rav-yehudah-b-yechezkel» wool root → ¬basis root amulet ∧ ¬alternative wool root) := by
  refine ⟨by decide, ?_⟩
  unfold cap alternative basis at *
  grind

theorem extraClassificationNeeded (wool : Prop) (root : Prop) (amulet : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabbi-hama-b-r-hanina» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (cap «rav-yehudah-b-yechezkel» wool root ∨ alternative wool root → (basis root amulet ↔ alternative wool root ∧ amulet)) := by
  refine ⟨by decide, ?_⟩
  unfold cap alternative basis at *
  grind

end Talmud.WoolCapOrRoot
