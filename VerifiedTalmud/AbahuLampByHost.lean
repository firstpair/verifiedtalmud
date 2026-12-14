import VerifiedTalmud.Catalog
/-! 14a:12. Record his reported conduct by the sage whose locale he visited. The report gives opposite conduct in the two places. The model covers only these two hosts. -/
namespace Talmud.AbahuLampByHost
open Catalog

def words : List String := ["ת\"ש", "דרבי", "אבהו", "כי", "איקלע", "לאתריה", "דרבי", "יהושע", "בן", "לוי", "הוה", "מטלטל", "שרגא", "וכי", "איקלע", "לאתריה", "דר'", "יוחנן", "לא", "הוה", "מטלטל", "שרגא"]

abbrev movedLamp (host : Person) : Bool := if host = «rabbi-yehoshua-b-levi» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 8 = ["לאתריה", "דרבי", "יהושע", "בן", "לוי", "הוה", "מטלטל", "שרגא"]) ∧
    (movedLamp «rabbi-yehoshua-b-levi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["לאתריה", "דר'", "יוחנן", "לא", "הוה", "מטלטל", "שרגא"]) ∧
    (movedLamp «rabbi-yochanan-b-napacha» = false ∧ movedLamp «rabbi-yehoshua-b-levi» ≠ movedLamp «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbahuLampByHost
