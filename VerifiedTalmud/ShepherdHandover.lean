import VerifiedTalmud.Catalog
/-! 6:2:2–3. A true flag means the flock was handed to a competent person. A true flag means the animal stood and grazed. A false flag means it only fell onto the plants. -/
namespace Talmud.ShepherdHandover
open Catalog

def paragraph2 : List String := ["הלכה:", "הִנִּיחָהּ", "בַּחַמָּה", "כול׳.", "תַּנֵּי.", "רוֹעֶה", "שֶׁמָּסַר", "צֹאנוֹ", "לָרוֹעֶה.", "הָרִאשׁוֹן", "חַיָיב", "וְהַשֵּׁינִי", "פָטוּר.", "רַב", "וְרֵישׁ", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "מִכֵּיוָן", "שֶׁמְּסָרָהּ", "לְבֶן", "דַּעַת", "פָּטוּר."]
def paragraph3 : List String := ["מְסָרָהּ", "לָרוֹעֶה", "וְנִכְנָס", "רוֹעֶה", "תַחְתָּיו.", "וְנָפְלָה", "לַגִּינָּה", "וְהִזִּיקָה", "מְשַׁלֵּם", "מַה", "שֶׁנֶּהֱנֵית.", "רַב", "הוּנָא", "אָמַר.", "בְּשֶׁנְּחַבְּטָהּ", "עַל", "גַּבֵּי", "עֲשָׂבִים.", "אֲבָל", "עָמְדָה", "וְרָעָת", "מְשַׁלֵּם", "מַה", "שֶׁהִזִּיקָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev exempt (competent : Bool) := competent
abbrev paysDamage (grazed : Bool) := grazed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 1 = ["רַב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["וְרֵישׁ", "לָקִישׁ"]) else
  if p = «rav-huna» then decide ((words.drop 34).take 2 = ["רַב", "הוּנָא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 18).take 5 = ["מִכֵּיוָן", "שֶׁמְּסָרָהּ", "לְבֶן", "דַּעַת", "פָּטוּר."]) ∧
    (exempt c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 37).take 4 = ["בְּשֶׁנְּחַבְּטָהּ", "עַל", "גַּבֵּי", "עֲשָׂבִים."] ∧
     (words.drop 41).take 6 = ["אֲבָל", "עָמְדָה", "וְרָעָת", "מְשַׁלֵּם", "מַה", "שֶׁהִזִּיקָה."]) ∧
    (paysDamage g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ShepherdHandover
