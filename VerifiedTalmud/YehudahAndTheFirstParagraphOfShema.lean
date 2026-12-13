import VerifiedTalmud.Catalog
/-! 2:1:3. Restrict attention to two paragraphs. The reader attentive to the first alone is the only one accepted by the first-paragraph standard and rejected by the all-paragraphs standard. Interchanging which paragraph received attention always preserves the stricter result. It changes the first-paragraph test exactly when one paragraph alone had attention. -/
namespace Talmud.YehudahAndTheFirstParagraphOfShema
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵה", "אִם", "אוֹמֵר", "אַתְּ", "שֶׁהוּא", "צָרִיךְ", "לְבָרֵךְ.", "בֵּירַךְ", "צָרִיךְ", "שֶׁיְּכַוֵּין", "אֶת", "לִבּוֹ", "בְכוּלָּן.", "הָתִיבוּן", "וְאֵינוֹ", "מַפְסִיק", "וְלֹא", "תַנִּינָתָהּ", "וְהָכָא", "אַף", "עַל", "גַּב", "דְּלֹא", "תַנִּינָתָהּ", "צָרִיךְ", "לְבָרֵךְ.", "זֹאת", "אוֹמֶרֶת", "צָרִיךְ", "לְכַוֵּין", "אֶת", "לִבּוֹ", "בְכוּלָּן.", "נִישְׁמְעִינָהּ", "מִן", "הֲדָא", "רִבִּי", "אַחַי", "אוֹמֵר", "מִשׁוּם", "רִבִּי", "יְהוּדָה", "אִם", "כִּיוֵּן", "לִבּוֹ", "בְּפֶרֶק", "רִאשוֹן", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "כִּיוֵּן", "לִבּוֹ", "בְּפֶרֶק", "שֵׁינִי", "יָצָא."]

def sufficient (allRequired first second : Bool) := first && (!allRequired || second)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["צָרִיךְ", "שֶׁיְּכַוֵּין", "אֶת", "לִבּוֹ", "בְכוּלָּן."] ∧
     (words.drop 44).take 14 = ["אִם", "כִּיוֵּן", "לִבּוֹ", "בְּפֶרֶק", "רִאשוֹן", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "כִּיוֵּן", "לִבּוֹ", "בְּפֶרֶק", "שֵׁינִי", "יָצָא."]) ∧
    (sufficient true a b ≠ sufficient false a b ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 7 = ["זֹאת", "אוֹמֶרֶת", "צָרִיךְ", "לְכַוֵּין", "אֶת", "לִבּוֹ", "בְכוּלָּן."] ∧
     (words.drop 44).take 5 = ["אִם", "כִּיוֵּן", "לִבּוֹ", "בְּפֶרֶק", "רִאשוֹן"]) ∧
    (sufficient true a b = sufficient true b a ∧ (sufficient false a b ≠ sufficient false b a ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YehudahAndTheFirstParagraphOfShema
