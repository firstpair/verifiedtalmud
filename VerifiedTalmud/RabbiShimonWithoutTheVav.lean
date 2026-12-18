import VerifiedTalmud.Catalog
/-! 6b:18. The flags say whether the vav is expounded and whether another source delays the test. There is still the case of witnesses overseas, another source. -/
namespace Talmud.RabbiShimonWithoutTheVav
open Catalog

def words : List String := ["ורבי", "שמעון", "נהי", "דוי\"ו", "לא", "דריש", "והא", "איכא"]

abbrev delays2404 (vav otherSource : Bool) : Bool := vav || otherSource

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["נהי", "דוי\"ו", "לא", "דריש"]) ∧
    (delays2404 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 2 = ["והא", "איכא"]) ∧
    (delays2404 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiShimonWithoutTheVav
