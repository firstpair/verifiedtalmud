import VerifiedTalmud.Catalog
/-! 75a:17. Read the numeral as nine months and distinguish the mother’s status from the fetus being alive. The ruling continues beyond the page. Treat the age as an exact descriptor, without inferring a legal threshold. -/
namespace Talmud.HisdaIntroducesALiveNineMonthFetus
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "השוחט", "את", "הטרפה", "ומצא", "בה", "בן", "ט'", "חי"]

abbrev described (tereifa alive : Bool) (months : Nat) := tereifa = true ∧ alive = true ∧ months = 9

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 11 = ["אמר", "רב", "חסדא", "השוחט", "את", "הטרפה", "ומצא", "בה", "בן", "ט'", "חי"]) ∧
    (described true true 9 ∧ ¬ described true false 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 3 = ["בן", "ט'", "חי"]) ∧
    (described true true m ↔ m = 9) := by
  refine ⟨by decide, ?_⟩
  simp [described]

end Talmud.HisdaIntroducesALiveNineMonthFetus
