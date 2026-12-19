import VerifiedTalmud.Catalog
/-! 58a:1. Asked. Publicly known. -/
namespace Talmud.ArmedBandits
open Catalog

def words : List String := ["קוביוסטוס", "הגיעו", "מאי", "איכא", "לסטים", "מזויין", "או", "מוכתב", "למלכות", "הנהו", "קלא", "אית", "להו"]

abbrev known4016 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["קוביוסטוס", "הגיעו", "מאי", "איכא"]) ∧
    (known4016 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["הנהו", "קלא", "אית", "להו"]) ∧
    (known4016 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArmedBandits
