import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Jerusalem Rosh Hashanah 3:6:1–2. Compare the two tests
in the cited baraita for a plugged hole, before the reformulation. Do not
apply either test to a split shofar or infer a final ruling. -/
namespace Talmud.PatchedShofar
open Catalog

def soundTest (clear : Prop) := clear
def materialTest (p : Person) (same : Prop) := p = «rabbi-natan-habavli» ∧ same
def attribution2 : List String := ["הלכה:", "שׁוֹפָר", "שֶׁנִּסְדַּק", "וְדִיבְּקוֹ", "פָּסוּל.", "לְמִי", "נִצְרְכָה.", "לָרִבִּי", "נָתָן.", "דִּיבֵּק", "שִׁיבְרֵי", "שׁוֹפָרוֹת", "פָּסוּל.", "עוֹד", "הִיא", "דְרִבִּי", "נָתָן.", "נִיקַּב", "וּסְתָמוֹ.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "נָתָן", "הִיא.", "דְּתַנֵּי.", "נִיקֵּב", "וּסְתָמוֹ", "בֵין", "בְּמִינוֹ", "בֵין", "שֶׁלֹּא", "בְמִינוֹ.", "אִם", "הָיָה", "מְעַכֵּב", "אֶת", "הַתְּקִיעָה", "פָּסוּל.", "וְאִם", "לָאו", "כָּשֵׁר.", "רִבִּי", "נָתָן", "אוֹמֵר.", "בְּמִינוֹ", "כָשֵׁר.", "שֶׁלֹּא", "בְמִינוֹ", "פָסוּל.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "אִם", "הָיָה", "מְעַכֵּב", "אֶת", "הַתְּקִיעָה", "פָּסוּל.", "וְאִם", "לָאו", "כָּשֵׁר.", "רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "בְשֵׁם", "רִבִּי", "זְעוּרָה.", "וְהוּא", "שֶׁסְּתָמוֹ.", "אֲבָל", "אִם", "לֹא", "סְתָמוֹ", "כָשֵׁר.", "שֶׁכָּל", "הַקּוֹלוֹת", "כְּשֵׁירִין", "בַּשּׁוֹפָר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((attribution2.drop 7).take 2 = ["לָרִבִּי", "נָתָן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 22).take 3 = ["רִבִּי", "יוֹחָנָן.", "דְּרִבִּי"]) else
  if p = «rebbi-abba-b-zamina» then decide ((attribution2.drop 68).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "זְמִינָא"]) else
  false

theorem disagreement (s c : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-b-zamina» = true) ∧
    (¬(materialTest «rabbi-natan-habavli» s ↔ soundTest c) ↔
    (s ∧ ¬c) ∨ (c ∧ ¬s)) := by
  refine ⟨by decide, ?_⟩
  simp only [materialTest,soundTest]
  grind
theorem combined (s c : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-b-zamina» = true) ∧
    (materialTest «rabbi-natan-habavli» s ∧ soundTest c ↔ s ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [materialTest,soundTest]
theorem independent :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-b-zamina» = true) ∧
    ((∃ s c, materialTest «rabbi-natan-habavli» s ∧ ¬soundTest c) ∧
    (∃ s c, soundTest c ∧ ¬materialTest «rabbi-natan-habavli» s)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨True,False,⟨rfl,trivial⟩,id⟩,⟨False,True,trivial,fun h => h.2⟩⟩
def underZeira (p : Person) (plugged clear : Prop) := p = «rav-zera» ∧ (plugged → clear)
theorem unplugged (c : Prop) : (participant «rabbi-natan-habavli» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-b-zamina» = true) ∧
    (underZeira «rav-zera» False c ∧ ¬underZeira «rav-zera» True c ↔ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [underZeira]

end Talmud.PatchedShofar
