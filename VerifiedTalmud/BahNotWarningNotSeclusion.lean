import VerifiedTalmud.Catalog
/-! 3b:20–21. The flag says whether it concerns defilement itself. “Against her”. -/
namespace Talmud.BahNotWarningNotSeclusion
open Catalog

def paragraph20 : List String := ["האי", "מכי", "מצא", "בה", "ערות", "דבר", "נפקא", "מבה", "נפקא", "בה", "ולא", "בקינוי", "בה", "ולא", "בסתירה", "מיבעי", "ליה"]
def paragraph21 : List String := ["הכי", "נמי", "קאמר", "תלמוד", "לומר", "בה", "בה", "ולא", "בקינוי", "בה", "ולא", "בסתירה"]

def words : List String := paragraph20 ++ paragraph21
abbrev oneWitness3373 (defilement : Bool) : Bool := defilement

theorem textualCase  :
    ((words.drop 8).take 4 = ["נפקא", "בה", "ולא", "בקינוי"]) ∧
    (oneWitness3373 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["תלמוד", "לומר", "בה", "בה", "ולא", "בקינוי", "בה", "ולא", "בסתירה"]) ∧
    (oneWitness3373 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BahNotWarningNotSeclusion
