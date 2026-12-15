import VerifiedTalmud.Catalog
/-! 93a:16. One Sage forbids, one permits: exactly one of the two views forbids. The two Sages, written רב אמי ורב אסי, are left unnamed: the catalog does not settle whether they are the Babylonian Rav Assi or Rabbi Ammi and Rabbi Assi. Testicles crushed in the living animal but still attached; the flags mark crushing and attachment, and the stricter view applies only when both hold. -/
namespace Talmud.CrushedTesticlesDispute
open Catalog

def words : List String := ["ביעי", "חשילתא", "רב", "אמי", "ורב", "אסי", "חד", "אסר", "וחד", "שרי", "מאן", "דאסר"]

abbrev views : List Bool := [true, false]
abbrev forbids (crushed stillAttached : Bool) : Bool := crushed && stillAttached

theorem textualCase  :
    ((words.drop 6).take 4 = ["חד", "אסר", "וחד", "שרי"]) ∧
    ((views.filter id).length = 1 ∧ views.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 0).take 2 = ["ביעי", "חשילתא"]) ∧
    (forbids true true = true ∧ forbids c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CrushedTesticlesDispute
