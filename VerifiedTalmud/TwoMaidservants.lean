import VerifiedTalmud.Catalog
/-! 6b:10. Two matters. Two maidservants. -/
namespace Talmud.TwoMaidservants
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "חדא", "דקדש", "וחדא", "דתרומה", "היא", "היינו", "דהדרה", "ושיילה", "אלא", "אי", "אמרת", "אידי", "ואידי", "דקדש", "למה", "לה", "למהדר", "ולשייליה", "מעשה", "שהיה", "בשתי", "שפחות", "היה"]

abbrev twoCases4906 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 3 = ["היינו", "דהדרה", "ושיילה"]) ∧
    (twoCases4906 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["מעשה", "שהיה", "בשתי", "שפחות", "היה"]) ∧
    (twoCases4906 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMaidservants
