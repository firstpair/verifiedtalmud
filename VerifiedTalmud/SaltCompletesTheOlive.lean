import VerifiedTalmud.Catalog
/-! 108a:1. Flesh and salt in fractions of an olive-bulk, out of 4. Whether salt completes the measure. -/
namespace Talmud.SaltCompletesTheOlive
open Catalog

def words : List String := ["ראש", "בן", "יונה", "שאין", "בו", "כזית", "ומלח", "משלימו", "לכזית", "מהו"]

abbrev total2862 (flesh salt : Nat) : Nat := flesh + salt

theorem textualCase  :
    ((words.drop 0).take 6 = ["ראש", "בן", "יונה", "שאין", "בו", "כזית"]) ∧
    (total2862 3 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ומלח", "משלימו", "לכזית", "מהו"]) ∧
    (total2862 3 0 < 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaltCompletesTheOlive
