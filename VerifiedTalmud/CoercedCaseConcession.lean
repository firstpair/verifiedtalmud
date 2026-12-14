import VerifiedTalmud.Catalog
/-! 1:10:3. A true flag marks a woman who was coerced. Elsewhere Rabbi Yehoshua does not accept her statement. A true flag means practice follows Rabbi Yose, who spoke in the name of Rabbi Yoḥanan ben Nuri. -/
namespace Talmud.CoercedCaseConcession
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "תְּרֵיהוֹן", "אָמְרֵי", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יַנַּיי.", "מוֹדֶה", "רִבִּי", "יְהוֹשֻׁעַ", "בָּאֲנוּסָה.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מוֹדֶה", "רִבִּי", "יְהוֹשֻׁעַ", "בָּאֲנוּסָה.", "רַב", "חִיָיה", "בַּר", "אַשִּׁי", "אָמַר", "בְּשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "יוֹסֵי", "שֶׁאָמַר", "מִשֵּׁם", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "רִבִּי", "זְעִירָא", "בְעָא", "קוֹמֵי", "רִבִּי", "יָסָא.", "הֵיךְ", "עָבְדִין", "עוֹבְדָא.", "אָמַר", "לֵיהּ.", "כְּרִבִּי", "יוֹסֵי.", "שֶׁאָמַר", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]

abbrev yehoshuaBelieves (coerced : Bool) := coerced
abbrev practice (followsYose : Bool) := followsYose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 3).take 3 = ["חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 13).take 1 = ["יַנַּיי."]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 1 = ["יְהוֹשֻׁעַ"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 19).take 1 = ["חִזְקִיָּה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 21).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוֹחָנָן."]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 30).take 3 = ["חִיָיה", "בַּר", "אַשִּׁי"]) else
  if p = «rav» then decide ((words.drop 34).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 42).take 3 = ["יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  if p = «rav-zera» then decide ((words.drop 46).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 50).take 1 = ["יָסָא."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 14).take 4 = ["מוֹדֶה", "רִבִּי", "יְהוֹשֻׁעַ", "בָּאֲנוּסָה."]) ∧
    (yehoshuaBelieves c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 51).take 3 = ["הֵיךְ", "עָבְדִין", "עוֹבְדָא."] ∧
     (words.drop 56).take 2 = ["כְּרִבִּי", "יוֹסֵי."]) ∧
    (practice f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CoercedCaseConcession
