import VerifiedTalmud.Catalog
/-! 17b:3. The first flag selects the strict side of Rabbi Yirmeya’s question and the second means there was time to shave before the festival. Only the question is modeled, not its resolution. With the first flag false they may shave whether or not there was time. -/
namespace Talmud.ShavingWhenThereWasTime
open Catalog

def words : List String := ["והנזיר", "והמצורע", "מטומאתו", "לטהרתו:", "בעא", "מיניה", "רבי", "ירמיה", "מרבי", "זירא", "בשלא", "היה", "להם", "פנאי", "או", "דלמא", "אף", "בשהיה", "להם", "פנאי"]

abbrev mayShave (strictSide hadTime : Bool) := !(strictSide && hadTime)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 1 = ["זירא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 10 = ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "זירא", "בשלא", "היה", "להם", "פנאי"]) ∧
    (mayShave s t = false ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 14).take 6 = ["או", "דלמא", "אף", "בשהיה", "להם", "פנאי"]) ∧
    (mayShave false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShavingWhenThereWasTime
