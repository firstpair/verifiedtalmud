import VerifiedTalmud.Catalog
/-! 58b:19. Model the two reported grounds for the exception without treating the absence of both as a ruling on every other case. Equivalence to a qualifying city supplies an independent ground exactly when the original condition is absent. -/
namespace Talmud.DukeretCityComparison
open Catalog

def words : List String := ["אמר", "רב", "אשי", "עיר", "שיש", "בה", "חזירים", "אין", "חוששין", "לכתמים", "אמר", "ר\"נ", "בר", "יצחק", "והא", "דדוקרת", "כעיר", "שיש", "בה", "חזירים", "דמיא"]

abbrev cityException (pigs comparable : Bool) := pigs || comparable

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 13).take 1 = ["יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "אשי", "עיר", "שיש", "בה", "חזירים", "אין", "חוששין", "לכתמים"]) ∧
    (cityException true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 7 = ["והא", "דדוקרת", "כעיר", "שיש", "בה", "חזירים", "דמיא"]) ∧
    (cityException p true ≠ cityException p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DukeretCityComparison
