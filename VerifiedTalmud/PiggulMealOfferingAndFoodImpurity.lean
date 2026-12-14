import VerifiedTalmud.Catalog
/-! 101a:17. The first flag marks a meal offering rendered piggul, the second Rabbi Shimon’s view. Plain Rabbi Shimon of the tannaitic tradition is taken to be Rabbi Shimon bar Yoḥai. The flags are as before. Rabbi Oshaya’s report concerns only the piggul offering; an offering that is not piggul is food in every view. -/
namespace Talmud.PiggulMealOfferingAndFoodImpurity
open Catalog

def words : List String := ["אמר", "רבי", "אושעיא", "שמעתי", "פיגל", "במנחה", "לרבי", "שמעון", "אינו", "מטמא", "טומאת", "אוכלין", "דתנן", "הערלה", "וכלאי", "הכרם"]

abbrev foodImpure (piggul shimonView : Bool) : Bool := !(piggul && shimonView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אושעיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["לרבי", "שמעון", "אינו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["פיגל", "במנחה", "לרבי", "שמעון"]) ∧
    (foodImpure true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 4 = ["אינו", "מטמא", "טומאת", "אוכלין"]) ∧
    (foodImpure false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PiggulMealOfferingAndFoodImpurity
