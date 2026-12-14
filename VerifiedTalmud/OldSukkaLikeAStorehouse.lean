import VerifiedTalmud.Catalog
/-! 1:9:3. A true flag means the covering looks like a storehouse. In that case the covering was not made for the festival and does not look like a storehouse. -/
namespace Talmud.OldSukkaLikeAStorehouse
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִפְּנֵי", "שֶׁהִיא", "נִרְאֵית", "כְּאוֹצָר.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "תַּעֲשֶׂה", "לְךָ.", "לֹא", "מִן", "הֶעָשׂוּי", "לָךְ.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן.", "וְיֵשׁ", "בָּהּ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "חִיָיה", "פְסוּלָה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "כְּשֵׁירָה."]

abbrev yohananFit (looksLikeStore : Bool) := !looksLikeStore
abbrev hiyyaFit (madeForTheFestival : Bool) := madeForTheFestival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 10).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 4 = ["מִפְּנֵי", "שֶׁהִיא", "נִרְאֵית", "כְּאוֹצָר."]) ∧
    (yohananFit s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 23).take 5 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "חִיָיה", "פְסוּלָה."] ∧
     (words.drop 28).take 5 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "כְּשֵׁירָה."]) ∧
    (hiyyaFit false = false ∧ yohananFit false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldSukkaLikeAStorehouse
