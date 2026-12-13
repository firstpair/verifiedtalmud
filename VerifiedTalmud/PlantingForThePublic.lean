import VerifiedTalmud.Catalog
/-! 1:2:6. For deliberately planted trees in this comparison, a public purpose leaves the rule unchanged. The distinction turns on the site. Within the stated cases, spontaneous growth or planting on the public ground described here suffices for exemption. Public benefit by itself does not. -/
namespace Talmud.PlantingForThePublic
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "תִּיפְתָּר", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר.", "דְּתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר", "מִשְּׁמוֹ", "הַנּוֹטֵעַ", "לָרַבִּים", "חַיָיב", "בְּעָרְלָה.", "עָלָה", "מֵאֵילָיו", "פָּטוּר", "מִן", "הָעָרְלָה.", "הַנּוֹטֵעַ", "לָרַבִּים", "חַיָיב", "בִּרְשׁוּת", "הָרַבִּים", "פָּטוּר.", "הַנּוֹטֵעַ", "לָרַבִּים", "חַיָיב", "כְּנוֹטֵעַ", "בְּתוֹךְ", "שֶׁלּוֹ.", "לִרְשׁוּת", "הָרַבִּים", "פָּטוּר", "בְּשֶׁגָּזַל", "קַרְקַע.", "וְיֵשׁ", "קַרְקַע", "נִגְזָל.", "אָמַר", "רִבִּי", "הִילָא", "אַף", "עַל", "פִּי", "שׁאֵין", "קַרְקַע", "נִגְזָל", "יֵשׁ", "יִיאוּשׁ", "לְקַרְקַע."]

def subjectToOrlah (planted privateSite _publicBenefit : Bool) := planted && privateSite

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 11).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 26).take 6 = ["הַנּוֹטֵעַ", "לָרַבִּים", "חַיָיב", "בִּרְשׁוּת", "הָרַבִּים", "פָּטוּר."] ∧
     (words.drop 32).take 6 = ["הַנּוֹטֵעַ", "לָרַבִּים", "חַיָיב", "כְּנוֹטֵעַ", "בְּתוֹךְ", "שֶׁלּוֹ."]) ∧
    (subjectToOrlah true s true = subjectToOrlah true s false ∧ (subjectToOrlah true s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 21).take 5 = ["עָלָה", "מֵאֵילָיו", "פָּטוּר", "מִן", "הָעָרְלָה."] ∧
     (words.drop 38).take 5 = ["לִרְשׁוּת", "הָרַבִּים", "פָּטוּר", "בְּשֶׁגָּזַל", "קַרְקַע."]) ∧
    (subjectToOrlah p s true = false ↔ p = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.PlantingForThePublic
