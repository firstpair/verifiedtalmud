import VerifiedTalmud.Catalog
/-! 20b:1. The flags mark that the examiner is an expert and that he uses water. Rabbi Ḥanina is expert, so he may. He is taken as Rabbi Ḥanina bar Ḥama, the expert in examining blood; the English supplies the speaker, Rabbi Yishmael son of Rabbi Yosei, whom the Hebrew does not name. Same flags. Others are not so wise and need water. -/
namespace Talmud.OnlyRabbiHaninaIsSoWise
open Catalog

def words : List String := ["רבי", "חנינא", "הוא", "דחכים", "כולי", "עלמא", "לאו", "חכימי", "הכי"]

abbrev mayExamineDry (expert withWater : Bool) : Bool := expert || withWater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["רבי", "חנינא", "הוא", "דחכים"]) ∧
    (mayExamineDry true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 5 = ["כולי", "עלמא", "לאו", "חכימי", "הכי"]) ∧
    (mayExamineDry false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OnlyRabbiHaninaIsSoWise
