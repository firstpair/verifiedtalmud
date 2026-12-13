import VerifiedTalmud.Catalog
/-! 6:1:15. Rav Huna distinguishes drinks from food. Rabbi Isaac bar Mari reports in Rabbi Yoḥanan’s name that even food must be expelled. Only solids separate the rulings. The verse about a mouth full of praise supports the stricter account. Both opinions require expulsion when the forgotten blessing concerns a drink. -/
namespace Talmud.FoodBeforeBlessing
open Catalog

def words : List String := ["רַב", "הוּנָא", "אָמַר", "הֲרֵי", "שֶׁנָּתַן", "לְתוֹךְ", "פִּיו", "וְשָׁכַח", "וְלֹא", "בֵּירַךְ", "אִם", "הָיוּ", "מַשְׁקִין", "פּוֹלְטָן.", "אִם", "הָיוּ", "אוֹכְלִין", "מְסַלְּקָן", "לִצְדָדִין.", "רִבִּי", "יִצְחָק", "בַּר", "מַרִי", "קוֹמוֹי", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "אָבוּן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אֲפִילוּ", "אוֹכְלִין", "פּוֹלְטָן", "דִּכְתִיב", "יִמָּלֵא", "פִי", "תְּהִילָּתֶךָ", "כָּל", "הַיּוֹם", "תִּפְאַרְתֶּךָ."]

def remove (speaker : Person) (drink : Bool) := drink || decide (speaker = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rebbi-isaac-b-mari» then decide ((words.drop 19).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "מַרִי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rebbi-isaac-b-mari» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 9 = ["אִם", "הָיוּ", "מַשְׁקִין", "פּוֹלְטָן.", "אִם", "הָיוּ", "אוֹכְלִין", "מְסַלְּקָן", "לִצְדָדִין."] ∧
     (words.drop 32).take 3 = ["אֲפִילוּ", "אוֹכְלִין", "פּוֹלְטָן"]) ∧
    (remove «rav-huna» d ≠ remove «rabbi-yochanan-b-napacha» d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rebbi-isaac-b-mari» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 6 = ["יִמָּלֵא", "פִי", "תְּהִילָּתֶךָ", "כָּל", "הַיּוֹם", "תִּפְאַרְתֶּךָ."]) ∧
    ((remove «rav-huna» d = true ∧ remove «rabbi-yochanan-b-napacha» d = true) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FoodBeforeBlessing
