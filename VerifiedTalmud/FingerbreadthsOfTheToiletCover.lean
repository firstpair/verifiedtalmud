import VerifiedTalmud.Catalog
/-! 10b:14–15. Rav Dimi: two fingers on each side and two between, twelve half-fingers; Ravin: one and a half on each side and one between, eight half-fingers. In each the leather standing (eight or six halves) exceeds the gap (four or two). Rav Dimi: they do not disagree; his measure is for a large cover and Ravin’s for a small one. -/
namespace Talmud.FingerbreadthsOfTheToiletCover
open Catalog

def paragraph14 : List String := ["וכמה", "כי", "אתא", "רב", "דימי", "אמר", "אצבעיים", "מכאן", "ואצבעיים", "מכאן", "ואצבעיים", "ריוח", "באמצע", "כי", "אתא", "רבין", "אמר", "אצבע", "ומחצה", "מכאן", "ואצבע", "ומחצה", "מכאן", "ואצבע", "ריוח", "באמצע"]
def paragraph15 : List String := ["א\"ל", "אביי", "לרב", "דימי", "מי", "פליגיתו", "א\"ל", "לא", "הא", "ברברבתא", "הא", "בזוטרתא", "ולא", "פליגין"]

def words : List String := paragraph14 ++ paragraph15
abbrev dimiHalves : Nat := 4 + 4 + 4
abbrev ravinHalves : Nat := 3 + 3 + 2
abbrev measureFor (large : Bool) : Nat := if large then dimiHalves else ravinHalves

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 1).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «ravin» then decide ((words.drop 13).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «abaye» then decide ((words.drop 26).take 4 = ["א\"ל", "אביי", "לרב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["אצבעיים", "מכאן", "ואצבעיים", "מכאן", "ואצבעיים", "ריוח", "באמצע"]) ∧
    (dimiHalves = 12 ∧ ravinHalves = 8 ∧ 4 + 4 > 4 ∧ 3 + 3 > 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 6 = ["הא", "ברברבתא", "הא", "בזוטרתא", "ולא", "פליגין"]) ∧
    (measureFor true = 12 ∧ measureFor false = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FingerbreadthsOfTheToiletCover
