import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InterruptedSong
open Catalog
set_option autoImplicit false

def song (p : Person) (t d l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ t ∧ (d → l) ∨ p=«rabbi-shimon-b-lakish» ∧ ¬t ∧ (d → l)

def attribution10 : List String := ["תַּנֵּי.", "רִבִּי", "יּוֹסֵי", "אוֹמֵר.", "יוֹם", "שֶׁחָרַב", "הַבַּיִת", "הָיָה", "מוֹצָאֵי", "שַׁבָּת", "וּמוֹצָאֵי", "שְׁמִיטָּה", "וּמִשְׁמַרְתּוֹ", "שֶׁלְיְהוֹיָרִיב", "בְּתִשְׁעָה", "בִאַב.", "וְכֵן", "בַּשֵּׁינִי.", "בָּזֶה", "וּבָזֶה", "הָיוּ", "הַלְוִיִּם", "עוֹמְדִין", "עַל", "הַדּוּכָן", "וְאוֹמְרִין", "וַיָּשֶׁב", "עֲלֵיהֶם", "אֶת", "אוֹנָם", "וּבְרָעָתָם", "יַצְמִיתֵם", "יַצְמִיתֵם", "יי", "אֱלֹהֵינוּ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "מָהוֹ", "לוֹמַר", "שִׁיר", "בְּלָא", "נְסָכִים.", "אָמַר", "לֵיהּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "דְתַנֵּי.", "בָּזֶה", "וּבָזֶה", "הָיוּ", "הַלְוִיִּם", "עוֹמְדִין", "עַל", "הַדּוּכָן", "וְאוֹמְרִין", "וַיָּשֶׁב", "עֲלֵיהֶם", "אֶת", "אוֹנָם", "וגו׳.", "רִבִּי", "אַבָּהוּ", "אָמַר.", "אִיתְפַּלְּגוֹן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אוֹמְרִין", "שִׁיר", "בְּלָא", "נְסָכִים.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֵין", "אוֹמְרִין", "שִׁיר", "בְּלָא", "נְסָכִים.", "הָתִיב", "רִבִּי", "יוֹחָנָן", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וְהָתַנֵּי.", "בָּזֶה", "וּבָזֶה", "הָיוּ", "הַלְוִיִּם", "עוֹמְדִים", "עַל", "הַדּוּכָן", "וְאוֹמְרִין", "וַיָּשֶׁב", "עֲלֵיהֶם", "אֶת", "אוֹנָם.", "אָמַר", "לֵיהּ", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מָה", "אַתְּ", "שְׁמַע", "מִינָּהּ.", "אָמַר", "לֵיהּ.", "מְאַחַר", "שֶׁאִילּוּ", "נְסָכִים", "הָיוּ", "זְמַנּוֹ", "שֶׁלְשִׁיר", "הָיָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "שִׁירוֹ", "שֶׁל", "יוֹם.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "שִׁירוֹ", "שֶׁל", "אֶתְמוֹל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution10.drop 1).take 3 = ["רִבִּי", "יּוֹסֵי", "אוֹמֵר."]) else
  if p = «yehoyariv» then decide ((attribution10.drop 12).take 2 = ["וּמִשְׁמַרְתּוֹ", "שֶׁלְיְהוֹיָרִיב"]) else
  if p = «rabbi-abahu» then decide ((attribution10.drop 67).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem reading (t d l : Prop) (x : song «rabbi-yochanan-b-napacha» t d l ∨ song «rabbi-shimon-b-lakish» t d l) (h : ¬l) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «yehoyariv» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬d ∧ (t ↔ song «rabbi-yochanan-b-napacha» t d l)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold song at *
  grind

theorem evidence (d l : Prop) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «yehoyariv» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((song «rabbi-yochanan-b-napacha» True d l ∧ song «rabbi-shimon-b-lakish» False d l) ↔ (d → l)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold song at *
  grind

end Talmud.InterruptedSong
