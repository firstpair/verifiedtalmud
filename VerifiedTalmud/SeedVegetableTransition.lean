import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeedVegetableTransition
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:5:9–10.
MODELING: Compare the two new years for the seed itself, whose status is stated even for dual purpose. Assume at least one sowing purpose. -/

def enterSeven (seedPurpose : Prop) := seedPurpose

def enterEight (seedPurpose : Prop) (leafPurpose : Prop) := leafPurpose ∧ ¬seedPurpose

def attribution9 : List String := ["זְרָעוֹ", "לְזֶרַע", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "שְׁבִיעִית", "וְנִכְנְסָה", "שְׁבִיעִית", "בֵּין", "זַרְעוֹ", "בֵּין", "יַרְקוֹ", "מוּתָּר.", "זְרָעוֹ", "לְיֶרֶק", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "הַשְּׁבִיעִית", "וְנִכְנְסָה", "שְׁבִיעִית", "בֵּין", "זַרְעוֹ", "בֵּין", "יַרְקוֹ", "אָסוּר.", "זְרָעוֹ", "לְזֶרַע", "וּלְיֶרֶק", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "הַשְּׁבִיעִית", "וְנִכְנְסָה", "שְׁבִיעִית", "פְּשִׁיטָא", "זַרְעוֹ", "מוּתָּר", "יַרְקוֹ", "מַהוּ.", "תַּנֵּי", "רִבִּי", "חִיָיה", "אָסוּר", "תַּנֵי", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "מוּתָּר.", "מָאן", "דְּאָמַר", "מוּתָּר", "דְּבַר", "תּוֹרָה", "מָאן", "דְּאָמַר", "אָסוּר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "רִבִּי", "סִימוֹן", "בַּר", "זְבִדָא", "בָּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵה", "וַאֲפִילוּ", "לְהַאֲכִיל", "אֶת", "בְּהֶמְתּוֹ", "יְהֵא", "אָסוּר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "אָמַר", "לֵיהּ", "לֹא", "יִתֵּן", "לֹא", "לִבְנוֹ", "וְלֹא", "לִשְׁלוּחוֹ", "וְלֹא", "יְהֵא", "לוֹקֵט", "עַל", "אוֹמָן.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּי", "רִבִּי", "בּוּן", "אִם", "נֶעֶקְרָה", "הַגּוּמָא", "מוּתָּר", "וַאֲפִילוּ", "כְּמָאן", "דְּאָמַר", "אָסוּר", "הָיָה", "לוֹקֵט", "וְנִמְצָא", "בְּתוֹכוֹ", "יֶרֶק", "מוּתָּר.", "כְּהָדָא", "בַּר", "נַשׁ", "עָאַל", "טָעוּן", "עֶשֶׂר", "מֵיסָרִן", "דְּלוּבִי", "מַעֲשֵׂר", "לְרִבִּי", "יִרְמְיָה.", "אָמַר", "לֵיהּ", "לֹא", "תֵיעָבֵד", "כֵּן", "לֹא", "תִלְקוֹט", "אֶלָּא", "צוֹרְכָה", "דְלֹפַּצָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution9.drop 41).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rebbi-halaphta-b-shal» then decide ((attribution9.drop 45).take 4 = ["רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל"]) else
  if p = «rebbi-simeon-b-zevida» then decide ((attribution9.drop 61).take 4 = ["רִבִּי", "סִימוֹן", "בַּר", "זְבִדָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 66).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution9.drop 92).take 5 = ["רִבִּי", "יוֹסֵה", "בֵּי", "רִבִּי", "בּוּן"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution9.drop 120).take 2 = ["לְרִבִּי", "יִרְמְיָה."]) else
  false

theorem complement (seedPurpose : Prop) (leafPurpose : Prop) : (participant «rabbi-chiyya» = true ∧
     participant «rebbi-halaphta-b-shal» = true ∧
     participant «rebbi-simeon-b-zevida» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    ((seedPurpose ∨ leafPurpose) → (enterSeven seedPurpose ↔ ¬enterEight seedPurpose leafPurpose)) := by
  refine ⟨by decide, ?_⟩
  unfold enterSeven enterEight at *
  grind

theorem detectingMixedPurpose (seedPurpose : Prop) (leafPurpose : Prop) : (participant «rabbi-chiyya» = true ∧
     participant «rebbi-halaphta-b-shal» = true ∧
     participant «rebbi-simeon-b-zevida» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (leafPurpose → (enterSeven seedPurpose ∧ ¬enterEight seedPurpose leafPurpose ↔ seedPurpose ∧ leafPurpose)) := by
  refine ⟨by decide, ?_⟩
  unfold enterSeven enterEight at *
  grind

end Talmud.SeedVegetableTransition
