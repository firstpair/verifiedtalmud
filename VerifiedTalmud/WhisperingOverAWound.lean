import VerifiedTalmud.Catalog
/-! 10:1:25. The flags mark reciting the healing verse, reciting the leprosy verse, and spitting. Rav requires the spitting. Even a verse with no healing content, the leprosy verse, said with spitting suffices; without spitting neither verse costs the share in this reading. -/
namespace Talmud.WhisperingOverAWound
open Catalog

def words : List String := ["וְהַלּוֹחֵשׁ", "עַל", "הַמַּכָּה", "וְאוֹמֵר", "כָּל", "הַמַּחֲלָה", "אֲשֶׁר", "שַׂמְתִּי", "בְמִצְרַיִם", "לֹא", "אָשִׂים", "עָלֶיךָ", "כִּי", "אֲנִי", "יְי", "רוֹפְאֶךָ.", "רַב", "אָמַר.", "וּבִלְבַד", "בְּרוֹקֵק.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "אֲפִילוּ", "אָמַר", "נֶגַע", "צָרַעַת", "כִּי", "תִהְיֶה", "בְּאָדָם", "וְרוֹקֵק", "אֵין", "לוֹ", "חֶלֶק", "לְעָתִיד", "לָבוֹא."]

abbrev losesShare (healingVerse leprosyVerse spits : Bool) : Bool := (healingVerse || leprosyVerse) && spits

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 3 = ["רַב", "אָמַר.", "וּבִלְבַד"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 20).take 6 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "אֲפִילוּ"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 3 = ["וְהַלּוֹחֵשׁ", "עַל", "הַמַּכָּה"] ∧
     (words.drop 16).take 4 = ["רַב", "אָמַר.", "וּבִלְבַד", "בְּרוֹקֵק."]) ∧
    (losesShare true l s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (h l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 25).take 8 = ["אֲפִילוּ", "אָמַר", "נֶגַע", "צָרַעַת", "כִּי", "תִהְיֶה", "בְּאָדָם", "וְרוֹקֵק"]) ∧
    (losesShare false true true = true ∧ losesShare h l false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.WhisperingOverAWound
