import VerifiedTalmud.Catalog
/-! 83a:1. Asked here. The alternative. -/
namespace Talmud.PermittedToReuven
open Catalog

def words : List String := ["מאי", "דאסר", "שרא", "לראובן", "מהו", "לראובן", "והוא", "הדין", "לשמעון", "והאי", "דקאמר", "לראובן", "משום", "דפתח", "ביה", "או", "דלמא", "לראובן", "דוקא"]

abbrev resolvedHere3340 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 2 = ["לראובן", "מהו"]) ∧
    (resolvedHere3340 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["או", "דלמא", "לראובן", "דוקא"]) ∧
    (resolvedHere3340 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedToReuven
