import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DrawingPriority
open Catalog
set_option autoImplicit false

def indispensable (p : Person) (d a : Prop) := p=«rabbi-yannai» ∧ (d ∧ ¬a)

def attribution7 : List String := ["וְנָתַן", "אַהֲרֹן.", "אִם", "נָתַן", "זָר", "כָּשֵׁר.", "וְדִכְוָותָהּ.", "אִם", "הֶעֱלָה", "זָר", "פָּסוּל.", "קוּל", "וָחוֹמֵר.", "מַה", "אִם", "נְתִינָה", "שֶׁכָּתוּב", "בָּהּ", "בְּנֵי", "אַהֲרֹן", "אִם", "נָתַן", "זָר", "כָּשֵׁר.", "הָעֲלִיָיה", "שֶׁאֵין", "כָּתוּב", "בָּהּ", "בְּנֵי", "אַהֲרֹן", "לֹא", "כָל", "שֶׁכֵּן.", "לֹא", "צוֹרְכָה", "דְלֹא.", "נְתִינָה", "שֶׁהִיא", "מְעַכֶּבֶת", "אִם", "נָתַן", "זָר", "כָּשֵׁר.", "הָעֲלִיָיה", "שֶׁאֵינָהּ", "מְעַכֶּבֶת", "אִם", "הֶעֱלָה", "זָר", "פָּסוּל.", "וְאָמַר", "רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָא", "בְשֵׁם", "רִבִּי", "יַנַּאי.", "הָעֲלִיָיה", "מִתּוֹךְ", "קַּילְפֵּי", "מְעַכֶּבֶת.", "אֵין", "נְתִינָה", "מְעַכֶּבֶת.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "קוֹבְעָן", "אֲפִילוּ", "בַפֶּה.", "סָבְרִין", "מֵימַר.", "אֲפִילוּ", "אֶחָד", "הַיּוֹם", "וְאֶחָד", "לְמָחָר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּוּ", "אָמַר.", "אֲפִילוּ", "אֶחָד", "הַיּוֹם", "וְאֶחָד", "לְמָחָר.", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יַנַּאי.", "לְאֵי", "זֶה", "דָבָר", "נֶאֱמַר", "גּוֹרָלוֹת.", "לְמִצְוָה.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "הַגּוֹרָל", "עוֹשֵׂהוּ", "חַטָּאת", "וְאֵין", "הַשֵּׁם", "עוֹשֵׂהוּ", "חַטָּאת.", "פָּתַר", "לָהּ", "בְּמַצְלִיחַ", "בַּגּוֹרָל.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "יַנַּיי.", "לֹא", "הִגְרִיל", "וְלֹא", "נִתְוַודֶּה", "כָשֵׁר.", "אֶלָּא", "שֶׁחִיסֵּר", "מִצְוָה", "אַחַת."]

def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((attribution7.drop 0).take 2 = ["וְנָתַן", "אַהֲרֹן."]) else
  if p = «rebbi-isaac-b-haqula» then decide ((attribution7.drop 51).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 65).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem reverse (d a : Prop) (h : indispensable «rabbi-yannai» d a) : (participant «aaron» = true ∧
     participant «rebbi-isaac-b-haqula» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬(d → a) ∧ ¬indispensable «rabbi-yannai» a d) := by
  refine ⟨by decide, ?_⟩
  unfold indispensable at *
  grind

theorem challenge (d a : Prop) (v : Prop) (x : indispensable «rabbi-yannai» d a) (y : v → ¬d) : (participant «aaron» = true ∧
     participant «rebbi-isaac-b-haqula» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬v ∧ ¬(¬a → v)) := by
  refine ⟨by decide, ?_⟩
  unfold indispensable at *
  grind

end Talmud.DrawingPriority
