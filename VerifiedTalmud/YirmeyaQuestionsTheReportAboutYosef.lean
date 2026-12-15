import VerifiedTalmud.Catalog
/-! 44a:22. Rabbi Yirmeya hears the report. The first slot is the recipient and the second the sage whose purported statement he questions. He asks whether a sage of Rav Yosef’s stature would say this. The words express doubt about the report and do not establish a ruling by Rav Yosef. -/
namespace Talmud.YirmeyaQuestionsTheReportAboutYosef
open Catalog

def words : List String := ["אמרוה", "קמיה", "דרבי", "ירמיה", "אמר", "גברא", "רבא", "כרב", "יוסף", "לימא", "כי", "הא", "מילתא"]

abbrev roles : Person × Person := («rabbi-yirmeyah»,«rav-yosef-b-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 2 = ["דרבי", "ירמיה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["כרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["אמרוה", "קמיה", "דרבי", "ירמיה"]) ∧
    (roles.1 = «rabbi-yirmeyah» ∧ roles.1 ≠ roles.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 8 = ["גברא", "רבא", "כרב", "יוסף", "לימא", "כי", "הא", "מילתא"]) ∧
    (roles.2 = «rav-yosef-b-chiyya» ∧ (words.reverse.take 4).reverse = ["לימא","כי","הא","מילתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YirmeyaQuestionsTheReportAboutYosef
