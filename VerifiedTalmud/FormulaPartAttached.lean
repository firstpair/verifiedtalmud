import VerifiedTalmud.Catalog
/-! 2:4:2. A true flag selects Rabbi Yoḥanan’s view and a false flag that of Reish Lakish. Compare the two rulings as the paragraph reports them. -/
namespace Talmud.FormulaPartAttached
open Catalog

def words : List String := ["הלכה:", "אֵין", "כּוֹתְבִין", "בִּמְחוּבָּר", "לַקַּרְקַע", "כול׳.", "לֵית", "הָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "כָּתַב", "תָּרְפּוֹ", "בַּטּוֹפֶס", "כָּשֵׁר.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "כָּתַב", "תָּרְפּוֹ", "כַּטּוֹפֶס", "פָּסוּל.", "שְׁמוּאֵל", "בַּר", "אַבָּא", "בָּעֵי.", "כְּתָבוֹ", "וַחֲתָמוֹ", "בְּתָלוּשׁ.", "חִיבְּרוֹ", "וּתְלָשׁוֹ", "וּנְתָנוֹ", "לָהּ.", "מַה", "אָמַר", "בָּהּ", "רִבִּי", "יוּדָה.", "רִבִּי", "אֶלְעָזָר", "אָמַר.", "רִבִּי", "אָבִין", "בָּעֵי.", "כְּתָבוֹ", "וַחֲתָמוֹ", "בְּתָלוּשׁ", "חִיבְּרוֹ", "תְלָשׁוֹ", "וַחֲתָמוֹ", "וּנְתָנוֹ", "לָהּ.", "מַה", "אָמְרִין", "בָּהּ", "רַבָּנִין."]

abbrev valid (yohanan : Bool) := yohanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 19).take 2 = ["רֵישׁ", "לָקִישׁ"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 4 = ["כָּתַב", "תָּרְפּוֹ", "בַּטּוֹפֶס", "כָּשֵׁר."]) ∧
    (valid y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 4 = ["כָּתַב", "תָּרְפּוֹ", "כַּטּוֹפֶס", "פָּסוּל."]) ∧
    (valid true ≠ valid false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FormulaPartAttached
