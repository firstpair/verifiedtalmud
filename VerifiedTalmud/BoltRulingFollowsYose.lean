import VerifiedTalmud.Catalog
/-! 10:10:4. The ruling is transmitted in Rav’s name. The transmitters report the ruling and are not themselves marked. -/
namespace Talmud.BoltRulingFollowsYose
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בַּר", "כַּהֲנָא", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "יוֹסֵי."]

abbrev decided (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 1).take 3 = ["בָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 5).take 3 = ["חִיָיה", "בַּר", "אַשִּׁי"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["כְרִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 3 = ["הֲלָכָה", "כְרִבִּי", "יוֹסֵי."]) ∧
    (decided «rabbi-yose-b-chalafta» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 10 = ["רִבִּי", "בָּא", "בַּר", "כַּהֲנָא", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב."]) ∧
    (∀ p : Person, decided p = true → p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.BoltRulingFollowsYose
