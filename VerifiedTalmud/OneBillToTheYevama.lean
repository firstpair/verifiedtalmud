import VerifiedTalmud.Catalog
/-! 50b:6. Count the acts; the flag selects Rabban Gamliel. A second act counts only for the Rabbis. Effective for both. -/
namespace Talmud.OneBillToTheYevama
open Catalog

def words : List String := ["גמ׳", "עד", "כאן", "לא", "פליגי", "אלא", "בגט", "אחר", "גט", "ומאמר", "אחר", "מאמר", "אבל", "גט", "אחד", "ביבמה", "[ומאמר", "אחד", "ביבמה]", "מהני", "מ\"ט"]

abbrev effective2442 (count : Nat) (gamliel : Bool) : Bool := count == 1 || !gamliel

theorem textualCase  :
    ((words.drop 1).take 11 = ["עד", "כאן", "לא", "פליגי", "אלא", "בגט", "אחר", "גט", "ומאמר", "אחר", "מאמר"]) ∧
    (effective2442 2 true = false ∧ effective2442 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["אבל", "גט", "אחד", "ביבמה"]) ∧
    (effective2442 1 true = true ∧ effective2442 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneBillToTheYevama
