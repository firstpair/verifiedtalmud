import VerifiedTalmud.Catalog
/-! 20b:1. The flag says whether midnight is the Torah time. How could we do it earlier? -/
namespace Talmud.AshesBeforeOrAfter
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "מחצות", "דאורייתא", "היא", "היכי", "מקדמינן", "(והיכי", "מאחרינן)"]

abbrev fixedByTorah3305 (midnight : Bool) : Bool := !midnight

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואי", "סלקא", "דעתך", "מחצות", "דאורייתא", "היא"]) ∧
    (fixedByTorah3305 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["היכי", "מקדמינן"]) ∧
    (fixedByTorah3305 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshesBeforeOrAfter
