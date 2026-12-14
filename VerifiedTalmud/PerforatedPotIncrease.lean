import VerifiedTalmud.Catalog
/-! 116a:4–5. The flag marks growth by the stated fraction while passing through the vineyard. Assume, with the usual reading, that the measure is one part in two hundred, and take a plant of 200·k units. -/
namespace Talmud.PerforatedPotIncrease
open Catalog

def paragraph4 : List String := ["מתיב", "רב", "שמעיה", "בר", "זעירא", "המעביר", "עציץ", "נקוב", "בכרם", "אם", "הוסיף", "מאתים", "אסור", "הוסיף", "אין", "לא", "הוסיף", "לא"]
def paragraph5 : List String := ["אמר", "אביי", "תרי", "קראי", "כתיבי", "כתיב", "(דברים", "כב,", "ט)", "פן", "תקדש", "המלאה", "וכתיב", "הזרע"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbidden (added : Bool) := added

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya-b-zeeira» then decide ((words.drop 2).take 3 = ["שמעיה", "בר", "זעירא"]) else
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-shemaya-b-zeeira» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 5 = ["הוסיף", "אין", "לא", "הוסיף", "לא"]) ∧
    (forbidden a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s k : Nat) :
    (inPassage «rav-shemaya-b-zeeira» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["אם", "הוסיף", "מאתים", "אסור"]) ∧
    (s = 200 * k → s / 200 = k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PerforatedPotIncrease
