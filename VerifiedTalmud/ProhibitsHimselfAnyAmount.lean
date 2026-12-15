import VerifiedTalmud.Catalog
/-! 74a:1. The amount and the usual threshold are illustrative numbers. Rabbi Akiva says a man forbids himself any amount. On the opposing view only an amount reaching the threshold is covered; the passage cites Rabbi Akiva to say otherwise. -/
namespace Talmud.ProhibitsHimselfAnyAmount
open Catalog

def words : List String := ["ואליבא", "דרבי", "עקיבא", "דאמר", "אדם", "אוסר", "עצמו", "בכל", "שהוא"]

abbrev oathCovers (followsAkiva : Bool) (amount threshold : Nat) : Bool := if followsAkiva then decide (0 < amount) else decide (threshold ≤ amount)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 3 = ["דרבי", "עקיבא", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["אדם", "אוסר", "עצמו", "בכל", "שהוא"]) ∧
    (oathCovers true 1 3 = true ∧ oathCovers true 0 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["ואליבא", "דרבי", "עקיבא"]) ∧
    (oathCovers false 1 3 = false ∧ oathCovers false 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitsHimselfAnyAmount
