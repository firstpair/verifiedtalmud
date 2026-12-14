import VerifiedTalmud.Catalog
/-! 18b:1. The flag selects Rabbi Yoḥanan’s view; the number counts the days between the signatures. The first view fears that he reconciled with his wife in between. Rabbi Yoḥanan holds it valid even across ten days, since a reconciliation would become known. -/
namespace Talmud.TenDaysAndNoFearOfReconciliation
open Catalog

def words : List String := ["חיישינן", "שמא", "פייס", "ורבי", "יוחנן", "אמר", "אפי'", "מכאן", "ועד", "עשרה", "ימים", "אם", "איתא", "דפייס", "קלא", "אית", "ליה", "למילתא"]

abbrev validDespiteDelay (yochananView : Bool) (daysBetweenSignatures : Nat) : Bool := daysBetweenSignatures == 0 || (yochananView && daysBetweenSignatures ≤ 10)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["חיישינן", "שמא", "פייס"]) ∧
    (validDespiteDelay false 3 = false ∧ validDespiteDelay false 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["אפי'", "מכאן", "ועד", "עשרה", "ימים"]) ∧
    (validDespiteDelay true 10 = true ∧ validDespiteDelay true 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenDaysAndNoFearOfReconciliation
