import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56a:2–3. The flag records that the item was included by the verse. The objection asks about Rabbi Shimon. The reply says the limit applies even for Rabbi Yehuda. -/
namespace Talmud.WhatWasIncluded
open Catalog

def paragraph2 : List String := ["מתקיף", "לה", "רבינא", "תינח", "לרבי", "יהודה", "לרבי", "שמעון", "מאי", "איכא", "למימר"]
def paragraph3 : List String := ["א\"ל", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "לרבי", "יהודה", "נמי", "מאי", "דאיתרבי", "איתרבי", "מאי", "דלא", "איתרבי", "לא", "איתרבי"]

def words : List String := paragraph2 ++ paragraph3
abbrev covered (included : Bool) := included

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 12).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["שמעון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 8 = ["מאי", "דאיתרבי", "איתרבי", "מאי", "דלא", "איתרבי", "לא", "איתרבי"]) ∧
    (covered i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 8 = ["תינח", "לרבי", "יהודה", "לרבי", "שמעון", "מאי", "איכא", "למימר"]) ∧
    (covered false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhatWasIncluded
