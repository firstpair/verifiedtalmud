import VerifiedTalmud.Catalog
/-! 43a:1. Do not teach. Through another too. -/
namespace Talmud.SaleAndSlaughterByAgent
open Catalog

def words : List String := ["נילף", "מיניה", "משום", "דהוה", "מעילה", "טביחה", "ומכירה", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין", "מעילה", "הא", "דאמרן", "טביחה", "ומכירה", "מאי", "היא", "אמר", "קרא", "(שמות", "כא,", "לז)", "וטבחו", "או", "מכרו", "מה", "מכירה", "ע\"י", "אחר", "אף", "טביחה", "על", "ידי", "אחר"]

abbrev viaAgent3715 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 6 = ["שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]) ∧
    (viaAgent3715 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 9 = ["מה", "מכירה", "ע\"י", "אחר", "אף", "טביחה", "על", "ידי", "אחר"]) ∧
    (viaAgent3715 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaleAndSlaughterByAgent
