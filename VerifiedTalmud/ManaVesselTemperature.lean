import VerifiedTalmud.Catalog
/-! 3:4:2. Comparing a cup-only qualification with the final purpose distinction, the two tests disagree only when taking the chill off in the original vessel. Across both possible vessels, the restrictive cup reading and the final reading always agree when the purpose is heating. Heating is necessary for agreement across both vessels. -/
namespace Talmud.ManaVesselTemperature
open Catalog

def words : List String := ["הלכה:", "מֵיחַם", "שֶׁפִּינָּהוּ", "לֹא", "יִתֵּן", "לְתוֹכוֹ", "צוֹנִין", "כול׳.", "רִבִּי", "בָּא", "בַּר", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיה", "בַּר", "בָּא.", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "שָׁנוּ", "אֶלָּא", "לְתוֹךְ", "הַכּוֹס.", "הָא", "לְתוֹכוֹ", "לֹא.", "אָמַר", "רִבִּי", "מָנָא.", "קַשִּׁיֵיתָהּ", "קוֹמֵי", "רִבִּי", "בָּא.", "לֹא", "תָנֵּי", "רִבִּי", "יוֹחָנָן", "עַל", "סוֹפָא", "לֹא", "תָנֵּי", "עַל", "רֵישָׁא.", "בִּשְׁבִיל", "שֶׁיֵיחַמּוּ.", "הָא", "לְהַפְשִׁירָן", "לֹא.", "אָתָא", "רִבִּי", "בָּא", "בַּר", "כַּהֲנָא", "רִבִּי", "חִיָיא", "בַּר", "אַשִּׁי", "בְשֵׁם", "רִבִּי.", "אִם", "לְחַמְמָן", "אָסוּר.", "אִם", "לְהַפְשִׁירָן", "מוּתָּר."]

def cupOnly (cup heating : Bool) := cup && !heating
def purposeOnly (heating : Bool) := !heating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 30).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 52).take 4 = ["רִבִּי", "בָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rabi» then decide ((words.drop 60).take 2 = ["בְשֵׁם", "רִבִּי."]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 8 = ["לֹא", "שָׁנוּ", "אֶלָּא", "לְתוֹךְ", "הַכּוֹס.", "הָא", "לְתוֹכוֹ", "לֹא."] ∧
     (words.drop 62).take 6 = ["אִם", "לְחַמְמָן", "אָסוּר.", "אִם", "לְהַפְשִׁירָן", "מוּתָּר."]) ∧
    (cupOnly c h ≠ purposeOnly h ↔ c = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 46).take 5 = ["בִּשְׁבִיל", "שֶׁיֵיחַמּוּ.", "הָא", "לְהַפְשִׁירָן", "לֹא."] ∧
     (words.drop 62).take 6 = ["אִם", "לְחַמְמָן", "אָסוּר.", "אִם", "לְהַפְשִׁירָן", "מוּתָּר."]) ∧
    ((cupOnly true h = purposeOnly h ∧ cupOnly false h = purposeOnly h) ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ManaVesselTemperature
