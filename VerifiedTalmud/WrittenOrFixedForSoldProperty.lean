import VerifiedTalmud.Catalog
/-! 50b:14–15. The flags mark that the obligation is written in the deed, that it is of a fixed amount, and Rabbi Ḥanina’s view. On Rabbi Yoḥanan’s reason only a written obligation is collected from buyers. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama, and Rabbi Asi, called Rav Asi in Rabbi Zeira’s question, as the Amora of the Land of Israel. The same flags. On Rabbi Ḥanina’s reason the produce cannot be collected because its amount was not fixed. -/
namespace Talmud.WrittenOrFixedForSoldProperty
open Catalog

def paragraph14 : List String := ["וכן", "אמר", "רבי", "אסי", "אמר", "ר'", "יוחנן", "לפי", "שאין", "כתובין", "אמר", "ליה", "רבי", "זירא", "לרב", "אסי", "והא", "מזון", "האשה", "והבנות", "דכמאן", "דכתיבי", "דמו", "וקתני", "אין", "מוציאין", "א\"ל", "מעיקרא", "הכי", "אתקון", "כתובין", "הן", "אצל", "בני", "חורין", "ואין", "כתובין", "הן", "אצל", "משועבדין"]
def paragraph15 : List String := ["ר'", "חנינא", "אמר", "לפי", "שאין", "קצובין"]

def words : List String := paragraph14 ++ paragraph15
abbrev fromSold (written fixed haninaView : Bool) : Bool := if haninaView then fixed else written

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 4 = ["וכן", "אמר", "רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["יוחנן", "לפי", "שאין", "כתובין"]) else
  if p = «rav-zera» then decide ((words.drop 11).take 4 = ["ליה", "רבי", "זירא", "לרב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 41).take 4 = ["חנינא", "אמר", "לפי", "שאין"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 7).take 3 = ["לפי", "שאין", "כתובין"]) ∧
    (fromSold false f false = false ∧ fromSold true f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 43).take 3 = ["לפי", "שאין", "קצובין"]) ∧
    (fromSold w false true = false ∧ fromSold w true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WrittenOrFixedForSoldProperty
