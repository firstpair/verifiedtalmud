import VerifiedTalmud.Catalog
/-! 4a:13. The order of festivals matters for one who vows, to know when he violates “do not delay”, and the mishna follows Rabbi Shimon (shimon-bar-yochai, the Tanna of the baraita). The flag marks a vow. Whether one vows, consecrates or pledges a valuation, once three festivals have passed he violates “do not delay”. -/
namespace Talmud.ThreeFestivalsAndDelayInVows
open Catalog

def words : List String := ["נפקא", "מינה", "לנודר", "למיקם", "עליה", "בבל", "תאחר", "ורבי", "שמעון", "היא", "דתניא", "אחד", "הנודר", "ואחד", "המקדיש", "ואחד", "המעריך", "כיון", "שעברו", "עליו", "ג'", "רגלים", "עובר", "בבל", "תאחר"]

abbrev delayed (festivals : Nat) : Bool := decide (3 ≤ festivals)
abbrev taughtBy (p : Person) (vow : Bool) : Bool := decide (p = «shimon-bar-yochai») && vow

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 10 = ["נפקא", "מינה", "לנודר", "למיקם", "עליה", "בבל", "תאחר", "ורבי", "שמעון", "היא"]) ∧
    (taughtBy «shimon-bar-yochai» v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 9 = ["אחד", "הנודר", "ואחד", "המקדיש", "ואחד", "המעריך", "כיון", "שעברו", "עליו"]) ∧
    (delayed 3 = true ∧ delayed 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeFestivalsAndDelayInVows
