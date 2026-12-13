import VerifiedTalmud.Catalog
/-! 1:1:7. Rabbi Yoḥanan transmits Rabbi Simai’s test. Where sowing is absent, the conjunction fails regardless of how growth is classified. Rabbi Yona gives another description of the exclusion. Replacing the two requirements by growth alone would change the result precisely for growth without sowing. This compares the words of the test. -/
namespace Talmud.TrufflesAndTheSowingCriterion
open Catalog

def words : List String := ["רִבִּי", "חִיָיא", "בַּר", "אָדָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "כְּמֵהִין", "וּפִטְרִיּוֹת", "מָהוּ", "שֶׁיְּהוּ", "חַיָיבִין", "בְּמַעְשְׂרוֹת.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "סִימַיי", "כְּתִיב", "עַשֵּׂר", "תְּעַשֵּׂר", "אֵת", "כָּל", "תְּבוּאַת", "זַרְעֶךָ.", "דָּבָר", "שֶׁהוּא", "נִזְרָע", "וּמַצְמִיחַ.", "יָצְאוּ", "כְּמֵהִין", "וּפִטְרִיּוֹת", "שֶׁאֵינָן", "נִזְרָעוֹת", "וּמַצְמִיחוֹת.", "רִבִּי", "יוֹנָה", "מַפִּיק", "לִישְׁנָא", "מִפְּנֵי", "שֶׁהָאָרֶץ", "פּוֹלְטָתָן."]

def crop (sown sprouts : Bool) := sown && sprouts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-simai» then decide ((words.drop 19).take 2 = ["רִבִּי", "סִימַיי"]) else
  if p = «rabbi-yonah» then decide ((words.drop 38).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 28).take 4 = ["דָּבָר", "שֶׁהוּא", "נִזְרָע", "וּמַצְמִיחַ."] ∧
     (words.drop 32).take 6 = ["יָצְאוּ", "כְּמֵהִין", "וּפִטְרִיּוֹת", "שֶׁאֵינָן", "נִזְרָעוֹת", "וּמַצְמִיחוֹת."]) ∧
    (crop false g = false ∧ crop true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 30).take 2 = ["נִזְרָע", "וּמַצְמִיחַ."] ∧
     (words.drop 42).take 3 = ["מִפְּנֵי", "שֶׁהָאָרֶץ", "פּוֹלְטָתָן."]) ∧
    (crop s g ≠ g ↔ s = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.TrufflesAndTheSowingCriterion
