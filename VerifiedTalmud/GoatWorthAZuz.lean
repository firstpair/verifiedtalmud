import VerifiedTalmud.Catalog
/-! 44b:17. Growth is counted in eighths of the full size; a small goat below a quarter (two eighths) still impedes growth, even one worth a zuz. Out of a full size of eight, reaching two eighths is a quarter, and then there is no concern. -/
namespace Talmud.GoatWorthAZuz
open Catalog

def words : List String := ["כל", "קטן", "מקטין", "אמר", "רב", "חסדא", "אפילו", "גדיא", "בר", "זוזא", "ולא", "אמרן", "אלא", "דלית", "ביה", "רבעא", "אבל", "אית", "ביה", "רבעא", "לית", "לן", "בה"]

abbrev stuntsGrowth (eighthsGrown : Nat) (small : Bool) : Bool := small && eighthsGrown < 2
abbrev quarterReached (eighthsGrown full : Nat) : Bool := 4 * eighthsGrown ≥ full

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 4 = ["אפילו", "גדיא", "בר", "זוזא"]) ∧
    (stuntsGrowth 1 true = true ∧ stuntsGrowth 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 7 = ["אבל", "אית", "ביה", "רבעא", "לית", "לן", "בה"]) ∧
    (quarterReached 2 8 = true ∧ quarterReached 1 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoatWorthAZuz
