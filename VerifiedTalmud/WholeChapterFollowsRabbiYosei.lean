import VerifiedTalmud.Catalog
/-! 82b:1. The first flag says the ruling follows Rabbi Yosei, as Rav Huna says of the whole chapter; the second that the vow concerns matters between husband and wife. For Rabbi Yosei the vow is not affliction, so he annuls it only as a matter between them. Only under Rabbi Yosei’s view, and only when the vow is not a matter between husband and wife. -/
namespace Talmud.WholeChapterFollowsRabbiYosei
open Catalog

def words : List String := ["ומתני'", "רבי", "יוסי", "היא", "דאמר", "רב", "הונא", "כוליה", "פרקין", "ר'", "יוסי", "היא", "ומאי", "אין", "יכול", "להפר", "משום", "עינוי", "נפש", "אבל", "מפר", "נדרים", "שבינו", "לבינה"]

abbrev husbandAnnuls (yoseiView betweenThem : Bool) : Bool := if yoseiView then betweenThem else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 13).take 11 = ["אין", "יכול", "להפר", "משום", "עינוי", "נפש", "אבל", "מפר", "נדרים", "שבינו", "לבינה"]) ∧
    (husbandAnnuls true false = false ∧ husbandAnnuls true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 2 = ["כוליה", "פרקין"]) ∧
    (husbandAnnuls a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WholeChapterFollowsRabbiYosei
