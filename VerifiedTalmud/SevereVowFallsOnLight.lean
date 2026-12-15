import VerifiedTalmud.Catalog
/-! 1:7:3. The first flag marks that the later declaration is the severer, the second that the earlier one is. A severe prohibition falls on a light one. Rebbi Ḥama the colleague of the rabbis (spelled חברין here) asks about “on me” followed by “this is”; Rebbi Ḥinena’s question is left unnamed. The flags are as before. A light prohibition does not fall on a severe one. -/
namespace Talmud.SevereVowFallsOnLight
open Catalog

def words : List String := ["אֵי", "זֶהוּ", "נֶדֶר", "שֶׁאָמְרוּ.", "בָּאוֹמֵר.", "הֲרֵי", "עָלַי", "עוֹלָה.", "וְאֵי", "זוֹ", "הִיא", "נְדָבָה", "שֶׁאָמְרוּ.", "בָּאוֹמֵר.", "הֲרֵי", "זוֹ", "עוֹלָה.", "רִבִּי", "חָמָא", "חַבֵרִין", "דְּרַבָּנִן", "בָּעֵי.", "אָמַר.", "הֲרֵי", "עָלַי.", "וְחָזַר", "וְאָמַר.", "הֲרֵי", "זֶה.", "רִבִּי", "חִינְנָה", "בָעֵי.", "לֹא", "מִסְתַּבְּרָא", "[דִּידָהּ]", "אָמַר.", "הֲרֵי", "זֶה.", "וְחָזַר", "וְאָמַר.", "הֲרֵי", "עָלַי.", "אִיסּוּר", "חָמוּר", "חָל", "עַל", "אִיסּוּר", "קַל.", "אֵין", "אִיסּוּר", "קַל", "חָל", "עַל", "אִיסּוּר", "חָמוּר."]

abbrev takesEffect (newSevere oldSevere : Bool) : Bool := newSevere || !oldSevere

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hama-the-colleague-of-the-rabbis» then decide ((words.drop 17).take 4 = ["רִבִּי", "חָמָא", "חַבֵרִין", "דְּרַבָּנִן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rebbi-hama-the-colleague-of-the-rabbis» = true ∧
     (words.drop 42).take 6 = ["אִיסּוּר", "חָמוּר", "חָל", "עַל", "אִיסּוּר", "קַל."]) ∧
    (takesEffect true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rebbi-hama-the-colleague-of-the-rabbis» = true ∧
     (words.drop 48).take 7 = ["אֵין", "אִיסּוּר", "קַל", "חָל", "עַל", "אִיסּוּר", "חָמוּר."]) ∧
    (takesEffect false o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SevereVowFallsOnLight
