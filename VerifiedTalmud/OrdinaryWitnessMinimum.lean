import VerifiedTalmud.Catalog
/-! 3b:22. Use the ordinary case described here and count only qualified witnesses. No other evidentiary requirements are modeled. Assume a minimum of two and no change in the remaining witnesses’ eligibility. -/
namespace Talmud.OrdinaryWitnessMinimum
open Catalog

def words : List String := ["וטומאה", "בעלמא", "בלא", "קינוי", "ובלא", "סתירה", "דלא", "מהימן", "עד", "אחד", "מנלן", "נאמר", "כאן", "כי", "מצא", "בה", "ערות", "דבר", "ונאמר", "להלן", "על", "פי", "שני", "עדים", "או", "על", "פי", "שלשה", "עדים", "יקום", "דבר", "מה", "דבר", "האמור", "להלן", "עדים", "שנים", "אף", "כאן", "עדים", "שנים"]

def sufficientCount (n : Nat) := 2 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 2).take 4 = ["בלא", "קינוי", "ובלא", "סתירה"] ∧
     (words.drop 37).take 4 = ["אף", "כאן", "עדים", "שנים"]) ∧
    ((¬ sufficientCount n ∧ sufficientCount (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold sufficientCount
  omega

theorem consequence (n : Nat) :
    ((words.drop 20).take 9 = ["על", "פי", "שני", "עדים", "או", "על", "פי", "שלשה", "עדים"]) ∧
    (sufficientCount (n-1) ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold sufficientCount
  omega

end Talmud.OrdinaryWitnessMinimum
