import VerifiedTalmud.Catalog
/-! 114a:14. The first flag marks an offering whose time has arrived, the second that it is offered in the Tabernacle. Rabbi Yirmeya draws the consequence that an offering whose time has not arrived is forbidden even in the Tabernacle as at Gilgal. The flags are as before. Granting that conclusion, an offering whose time has come but which is offered outside the Tabernacle is not permitted either, and Rabbi Yirmeya presses what then follows. -/
namespace Talmud.RabbiYirmeyaQuestionsRabbiZeira
open Catalog

def words : List String := ["אמר", "רבי", "ירמיה", "לרבי", "זירא", "אי", "הכי"]

abbrev mayOffer (timeArrived inTabernacle : Bool) : Bool := timeArrived && inTabernacle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["לרבי", "זירא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבי", "ירמיה", "לרבי", "זירא"]) ∧
    (mayOffer false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 2 = ["אי", "הכי"]) ∧
    (mayOffer a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RabbiYirmeyaQuestionsRabbiZeira
