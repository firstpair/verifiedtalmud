import VerifiedTalmud.Catalog
/-! 80a:11. Record the direction of the request as the paragraph states it. The messenger is Rabbi Yaakov son of Yaakov’s daughter. The route by the Ladder of Tyre ends with him. -/
namespace Talmud.ZeiraSendsQuestion
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "זירא", "לרבי", "יעקב", "(בריה)", "דבת", "יעקב", "כי", "מטית", "התם", "אקיף", "וזיל", "לסולמא", "דצור", "ובעי'", "מיניה", "מרב", "יעקב", "בר", "אידי"]

abbrev consult (p : Person) : Option Person := if p = «rav-zera» then some «rabbi-yaakov-b-idi» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 19).take 3 = ["יעקב", "בר", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 17).take 5 = ["מיניה", "מרב", "יעקב", "בר", "אידי"]) ∧
    (consult «rav-zera» = some «rabbi-yaakov-b-idi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 12).take 4 = ["אקיף", "וזיל", "לסולמא", "דצור"]) ∧
    (consult «rabbi-yaakov-b-idi» = none ∧ consult «rav-zera» ≠ consult «rabbi-yaakov-b-idi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraSendsQuestion
