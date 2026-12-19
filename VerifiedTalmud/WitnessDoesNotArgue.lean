import VerifiedTalmud.Catalog
/-! 4:6:2–3. Argues neither way. He may twist words. -/
namespace Talmud.WitnessDoesNotArgue
open Catalog

def paragraph2 : List String := ["הלכה:", "דִּינֵי", "מָמוֹנוֹת", "גוֹמְרִין", "בּוֹ", "בַיּוֹם", "כול׳.", "תַּנֵּי.", "הָעֵד", "אֵין", "מְלַמֵּד", "לֹא", "זְכוּת", "וְלֹא", "חוֹבָה.", "מְנָלָן.", "שֶׁנֶּאֱמַר", "וְעֵד", "לֹא", "יַעֲנֶה", "בְנֶפֶשׁ", "לָמוּת.", "וּמְנַיִין", "שֶׁאַף", "הוּא", "אֵין", "מְלַמֵּד", "לֹא", "זְכוּת", "וְלֹא", "חוֹבָה.", "תַּלְמוּד", "לוֹמַר", "וְהוּא", "לֹא", "יַעֲנֶה", "בְנֶפֶשׁ", "לָמוּת.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "פְּעָמִים", "שֶׁאָדָם", "רוֹאֶה", "אֶת", "עַצְמוֹ", "מִזְדַּמֵּם", "וּמַפְלִיג", "דְּבָרָיו", "שֶׁלֹּא", "יָמוּת."]
def paragraph3 : List String := ["וּמְנַיִין", "שֶׁצְּרִיכִין", "שְׁנֵי", "יָמִים", "סְמוּכִין", "זֶה", "לָזֶה."]

def words : List String := paragraph2 ++ paragraph3
abbrev argues4151 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 2 = ["רֵישׁ", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 7 = ["הָעֵד", "אֵין", "מְלַמֵּד", "לֹא", "זְכוּת", "וְלֹא", "חוֹבָה."]) ∧
    (argues4151 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 13 = ["רֵישׁ", "לָקִישׁ", "אָמַר.", "פְּעָמִים", "שֶׁאָדָם", "רוֹאֶה", "אֶת", "עַצְמוֹ", "מִזְדַּמֵּם", "וּמַפְלִיג", "דְּבָרָיו", "שֶׁלֹּא", "יָמוּת."]) ∧
    (argues4151 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessDoesNotArgue
