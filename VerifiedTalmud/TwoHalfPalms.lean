import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 109b:14. Count in units of half a palm tree. Rav Ashi asks whether people call two such halves a palm tree. A true flag means that common usage calls two halves a palm tree. The ruling in Rava’s name affirms that usage. -/
namespace Talmud.TwoHalfPalms
open Catalog

def words : List String := ["יתיב", "רב", "אשי", "וקא", "קשיא", "ליה", "מי", "קרו", "אינשי", "לתרי", "פלגי", "דיקלי", "דיקלא", "או", "לא", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמר", "אבימי", "מהגרוניא", "משמיה", "דרבא", "קרו", "אינשי", "לתרי", "פלגי", "דיקלי", "דיקלא:"]

abbrev fulfilled (usage : Bool) := usage

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «rav-mordekhai» then decide ((words.drop 18).take 1 = ["מרדכי"]) else
  if p = «avimi-of-hagronya» then decide ((words.drop 23).take 2 = ["אבימי", "מהגרוניא"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["דרבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «avimi-of-hagronya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 9 = ["מי", "קרו", "אינשי", "לתרי", "פלגי", "דיקלי", "דיקלא", "או", "לא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «avimi-of-hagronya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["הכי", "אמר", "אבימי", "מהגרוניא", "משמיה", "דרבא"]) ∧
    (fulfilled u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TwoHalfPalms
