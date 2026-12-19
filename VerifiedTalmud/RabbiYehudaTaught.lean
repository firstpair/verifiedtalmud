import VerifiedTalmud.Catalog
/-! 19a:22. Yes. Rabbi Yehuda. -/
namespace Talmud.RabbiYehudaTaught
open Catalog

def words : List String := ["והתניא", "רבי", "יהודה", "אומר"]

abbrev speaks4625 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 1 = ["והתניא"]) ∧
    (speaks4625 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 3 = ["רבי", "יהודה", "אומר"]) ∧
    (speaks4625 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYehudaTaught
