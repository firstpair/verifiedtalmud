import VerifiedTalmud.Catalog
/-! 66b:21. The arguments are the days of the fever and whether the dinar is pale (newly minted). The remedy is for a fever of one day and uses a pale dinar. Abaye’s mother has no catalog entry. The first flag marks a thread of hair, the second binding at the neckline. Both are needed. -/
namespace Talmud.PaleDinarAndSaltForAFever
open Catalog

def words : List String := ["ואמר", "אביי", "אמרה", "לי", "אם", "לאשתא", "בת", "יומא", "לישקול", "זוזא", "חיוורא", "וליזיל", "למלחתא", "וליתקול", "מתקליה", "מילחא", "ולצייריה", "בחללא", "דבי", "צואר", "בנירא", "ברקא"]

abbrev remedyFor (feverDays : Nat) (pale : Bool) : Bool := decide (feverDays = 1) && pale
abbrev bound (hairThread neckline : Bool) : Bool := hairThread && neckline

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["לאשתא", "בת", "יומא", "לישקול", "זוזא", "חיוורא"]) ∧
    (remedyFor 1 true = true ∧ remedyFor 2 true = false ∧ remedyFor 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 6 = ["ולצייריה", "בחללא", "דבי", "צואר", "בנירא", "ברקא"]) ∧
    (bound true n = n ∧ bound false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PaleDinarAndSaltForAFever
