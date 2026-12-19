import VerifiedTalmud.Catalog
/-! 111b:1. Under palm. Killed. -/
namespace Talmud.UnderPalmTree
open Catalog

def words : List String := ["האי", "מאן", "דמפני", "אגירדא", "דדיקלא", "אחדא", "ליה", "לדידיה", "רוח", "פלגא", "והאי", "מאן", "דמצלי", "רישיה", "אגירדא", "דדיקלא", "אחדא", "ליה", "רוח", "צרדא", "האי", "מאן", "דפסעי", "אדיקלא", "אי", "מיקטל", "קטיל", "אי", "איעקר", "מיעקר", "ומיית", "הנ\"מ", "דלא", "מנח", "כרעיה", "עילויה", "אבל", "מנח", "כרעיה", "עילויה", "לית", "לן", "בה"]

abbrev danger5691 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["האי", "מאן", "דמפני", "אגירדא", "דדיקלא"]) ∧
    (danger5691 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 3 = ["אי", "מיקטל", "קטיל"]) ∧
    (danger5691 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnderPalmTree
