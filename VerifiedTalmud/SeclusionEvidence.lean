import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeclusionEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 6:1:2.
MODELING: Test Zeira’s reconciliation by keeping actual seclusion and changing only required evidence. Weak denotes the additional lower standard. -/

def ordinary (p : Person) (warned : Prop) (secluded : Prop) (strong : Prop) := p=«rabbi-yannai» ∧ warned ∧ secluded ∧ strong

def reading (p : Person) (warned : Prop) (secluded : Prop) (strong : Prop) (weak : Prop) := p=«rav-zera» ∧ warned ∧ secluded ∧ (strong ∨ weak)

def attribution2 : List String := ["הלכה:", "מִי", "שֶׁקִּינֵּא", "לָהּ", "וְנִסְתְּרָה", "כול׳.", "רִבִּי", "יוֹחָנָן", "בְשֵׁם", "רִבִּי", "יַנַּיי.", "כָּל", "הָהֵן", "פִּירְקָא", "מִשֶּׁהִתְרָה", "בָהּ", "וְאָמַר", "לָהּ.", "אַל", "תִּיסְתְּרִי", "עִם", "אִישׁ", "פְּלוֹנִי.", "מִשֶׁקִּינֵּא", "לָהּ", "וְנִסְתְּרָה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֲפִילוּ", "לֹא", "נִסְתְּרָה.", "אָמַר", "רִבִּי", "זְעִירָא", "קוֹמֵי", "רִבִּי", "יָסָא.", "לֹא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "פְּלִיג.", "אֶלָּא", "סָבַר", "כְּהָהֵן", "תַּנָּיָיה", "וְהוּא", "מֵיקַל", "בְּעֵידֵי", "סְתִירָה.", "אֲנָן", "תַּנִּינָן.", "מַחֲלוֹקֶת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "סְתָם.", "אָמַר", "רִבִּי", "זְעִירָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "לֹא", "עַל", "מַה", "דְּרִבִּי", "אֱלִיעֶזֶר", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "פְּלִיג.", "אֶלָּא", "בְגִין", "דְּתַנִּינָן.", "רִבִּי", "יוֹשׁוּעַ", "אוֹמֵר", "עַד", "שֶׁיִּשְׂאוּ", "וְיִתְּנוּ", "בָהּ", "מוֹצְרוֹת", "בַּלְּבָנָה.", "רִבִּי", "אַבָּא", "מָרִי", "בָּעֵי.", "תַּמָּן", "אָמַר", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "כָּל", "מָקוֹם", "שֶּׁשִּׁנָּה", "רִבִּי", "מַחֲלוֹקֶת", "וְחָזַר", "וְשִׁנָּה", "סְתָם", "הֲלָכָה", "כִסְתָם.", "וָכָא", "הוּא", "אָמַר", "הָכֵין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 6).take 3 = ["רִבִּי", "יוֹחָנָן", "בְשֵׁם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution2.drop 26).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution2.drop 70).take 2 = ["דְּרִבִּי", "אֱלִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution2.drop 79).take 3 = ["רִבִּי", "יוֹשׁוּעַ", "אוֹמֵר"]) else
  if p = «rebbi-abba-mari» then decide ((attribution2.drop 88).take 3 = ["רִבִּי", "אַבָּא", "מָרִי"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution2.drop 94).take 3 = ["רִבִּי", "חִזְקִיָּה", "רִבִּי"]) else
  if p = «rabbi-abahu» then decide ((attribution2.drop 96).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  false

theorem witnessConcession (warned : Prop) (secluded : Prop) (strong : Prop) (weak : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rebbi-abba-mari» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (reading «rav-zera» warned secluded strong weak ∧ ¬ordinary «rabbi-yannai» warned secluded strong ↔ warned ∧ secluded ∧ weak ∧ ¬strong) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary reading at *
  grind

theorem noFactualWaiver (warned : Prop) (secluded : Prop) (strong : Prop) (weak : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rebbi-abba-mari» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (strong → weak → (reading «rav-zera» warned secluded strong weak ↔ warned ∧ secluded)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.SeclusionEvidence
