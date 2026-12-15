import VerifiedTalmud.Catalog
/-! 3:5:4–5. The first flag marks a gourd or pumpkin, the second one of the kinds eaten locally. All such gourds fall under the rules of the Greek gourd. The first flag marks heave, the second orlah. Heave applies always and orlah does not. Rebbi Yose, Rebbi Jonah’s colleague, is taken by assumption to be rabbi-yose-b-zevida. -/
namespace Talmud.HeaveAlwaysOrlahNot
open Catalog

def paragraph4 : List String := ["רִבִּי", "קְרִיסְפָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּל", "אִילֵּין", "קִירָיָיא", "וְקִרְוָותָא", "דַאֲנָן", "אָכְלִין", "דְּלַעַת", "יְוָונִית", "אִינּוּן."]
def paragraph5 : List String := ["רִבִּי", "יוֹנָה", "בָּעֵי.", "וְלָמָּה", "לֵי", "נָן", "אָמְרִין", "הָרָאוּי", "לִתְרוּמָה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "תְּרוּמָה", "נוֹהֶגֶת", "בַּכֹּל.", "עָרְלָה", "אֵינָהּ", "נוֹהֶגֶת", "בַּכֹּל."]

def words : List String := paragraph4 ++ paragraph5
abbrev greekGourd (gourd eatenLocally : Bool) : Bool := gourd && eatenLocally
abbrev alwaysApplies (isHeave isOrlah : Bool) : Bool := isHeave && !isOrlah

def inPassage (p : Person) : Bool :=
  if p = «rebbi-crispus» then decide ((words.drop 0).take 3 = ["רִבִּי", "קְרִיסְפָּא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yonah» then decide ((words.drop 14).take 3 = ["רִבִּי", "יוֹנָה", "בָּעֵי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 24).take 3 = ["לֵיהּ", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 9).take 4 = ["דַאֲנָן", "אָכְלִין", "דְּלַעַת", "יְוָונִית"]) ∧
    (greekGourd true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o : Bool) :
    (inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 30).take 3 = ["עָרְלָה", "אֵינָהּ", "נוֹהֶגֶת"]) ∧
    (alwaysApplies true false = true ∧ alwaysApplies false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HeaveAlwaysOrlahNot
