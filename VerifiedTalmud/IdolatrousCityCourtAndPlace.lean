import VerifiedTalmud.Catalog
/-! 2a:12. Add the seventy and the one that the Mishnah names. The flag marks a city on the frontier; the number counts the cities declared together. -/
namespace Talmud.IdolatrousCityCourtAndPlace
open Catalog

def words : List String := ["אין", "עושין", "עיר", "הנדחת", "אלא", "על", "פי", "בית", "דין", "של", "שבעים", "ואחד", "אין", "עושין", "עיר", "הנדחת", "בספר", "ולא", "שלש", "אבל", "עושין", "אחת", "או", "שתים"]

abbrev mayDeclare (onFrontier : Bool) (cities : Nat) := !onFrontier && decide (cities ≤ 2)

theorem textualCase (s h : Nat) :
    ((words.drop 7).take 5 = ["בית", "דין", "של", "שבעים", "ואחד"]) ∧
    (s = 70 → h = 1 → s + h = 71) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 16).take 8 = ["בספר", "ולא", "שלש", "אבל", "עושין", "אחת", "או", "שתים"]) ∧
    (mayDeclare false 1 = true ∧ mayDeclare false 2 = true ∧ mayDeclare false 3 = false ∧ mayDeclare true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatrousCityCourtAndPlace
