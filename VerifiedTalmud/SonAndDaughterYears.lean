import VerifiedTalmud.Catalog
/-! 18b:14–15. The flag says whether the years are those of valuations. “Son and daughter” would be superfluous. -/
namespace Talmud.SonAndDaughterYears
open Catalog

def paragraph14 : List String := ["ואלא", "למאן", "דאמר", "לערכין", "מ\"ט", "לא", "אמר", "ליוצא", "דופן", "דומיא", "דהנך", "מה", "הנך", "דכתיבא", "אף", "הנך", "דכתיבא"]
def paragraph15 : List String := ["ואידך", "אי", "סלקא", "דעתך", "דכתיבא", "האי", "שבבן", "ושבבת"]

def words : List String := paragraph14 ++ paragraph15
abbrev written3309 (valuation : Bool) : Bool := valuation

theorem textualCase  :
    ((words.drop 11).take 6 = ["מה", "הנך", "דכתיבא", "אף", "הנך", "דכתיבא"]) ∧
    (written3309 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["ואידך", "אי", "סלקא", "דעתך", "דכתיבא", "האי", "שבבן", "ושבבת"]) ∧
    (written3309 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonAndDaughterYears
