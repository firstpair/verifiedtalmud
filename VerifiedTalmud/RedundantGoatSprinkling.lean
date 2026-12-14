import VerifiedTalmud.Catalog
/-! 55a:2. A true flag means the rule can be derived from the parallel rite of the bull. Apply the same test to the phrases for sprinkling upward and downward. They differ exactly when only one is derivable. -/
namespace Talmud.RedundantGoatSprinkling
open Catalog

def words : List String := ["מנא", "הני", "מילי", "אמר", "רב", "אחא", "בר", "יעקב", "אמר", "רבי", "זירא", "אמר", "קרא", "(ויקרא", "טז,", "טו)", "והזה", "אותו", "על", "הכפורת", "ולפני", "הכפורת", "לא", "יאמר", "למטה", "בשעיר", "דלא", "צריך", "דגמר", "ממטה", "דפר"]

abbrev needed (derivable : Bool) := !derivable

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 5).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זירא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 22).take 9 = ["לא", "יאמר", "למטה", "בשעיר", "דלא", "צריך", "דגמר", "ממטה", "דפר"]) ∧
    (needed d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 16).take 6 = ["והזה", "אותו", "על", "הכפורת", "ולפני", "הכפורת"]) ∧
    (needed a ≠ needed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RedundantGoatSprinkling
