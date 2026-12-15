import VerifiedTalmud.Catalog
/-! 49a:1. The first flag marks Rabbi Shimon’s view, the second an examination after the age of majority. On his view the presumption is not relied on. Rabbi Shimon is taken as the Tanna Rabbi Shimon bar Yoḥai. Rava’s presumption that a girl who reached majority has grown signs; without Rabbi Shimon’s view it applies after majority. -/
namespace Talmud.RabbiShimonAndRavasPresumption
open Catalog

def words : List String := ["ואיבעית", "אימא", "רבי", "שמעון", "ולאחר", "הפרק", "ולית", "ליה", "חזקה", "דרבא"]

abbrev reliesOnPresumption (shimonView afterMajority : Bool) : Bool := !shimonView && afterMajority

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["רבי", "שמעון"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ואיבעית", "אימא", "רבי", "שמעון", "ולאחר", "הפרק"]) ∧
    (reliesOnPresumption true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["ולית", "ליה", "חזקה", "דרבא"]) ∧
    (reliesOnPresumption false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RabbiShimonAndRavasPresumption
