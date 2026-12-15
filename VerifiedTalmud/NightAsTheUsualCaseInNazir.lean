import VerifiedTalmud.Catalog
/-! 66a:9. Compare a restriction to night with a description of the usual case. Both accommodate the example. The reply declines to infer a requirement from customary timing. This tests the readings without deciding the separate evening argument. -/
namespace Talmud.NightAsTheUsualCaseInNazir
open Catalog

def words : List String := ["ומ\"ד", "מלפנות", "ערב", "הכתיב", "מקרה", "לילה", "א\"ל", "אורחא", "דקרי", "למתיא", "בליליא:"]

abbrev compatible (onlyNight night : Bool) := !onlyNight || night

theorem textualCase (r : Bool) :
    ((words.drop 3).take 3 = ["הכתיב", "מקרה", "לילה"]) ∧
    (compatible r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Bool) :
    ((words.drop 7).take 4 = ["אורחא", "דקרי", "למתיא", "בליליא:"]) ∧
    (compatible true n ≠ compatible false n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NightAsTheUsualCaseInNazir
