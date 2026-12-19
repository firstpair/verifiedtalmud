import VerifiedTalmud.Catalog
/-! 47b:4. The flag says whether he is an am haaretz. Not counted. -/
namespace Talmud.SamaritanInZimun
open Catalog

def words : List String := ["והכותי", "מזמנין", "עליו:", "אמאי", "לא", "יהא", "אלא", "עם", "הארץ", "ותניא", "אין", "מזמנין", "על", "ע\"ה"]

abbrev counted3597 (amHaaretz : Bool) : Bool := !amHaaretz

theorem textualCase  :
    ((words.drop 0).take 3 = ["והכותי", "מזמנין", "עליו:"]) ∧
    (counted3597 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["ותניא", "אין", "מזמנין", "על", "ע\"ה"]) ∧
    (counted3597 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamaritanInZimun
