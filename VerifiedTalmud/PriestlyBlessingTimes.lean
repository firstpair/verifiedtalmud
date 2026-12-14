import VerifiedTalmud.Catalog
/-! 26a:3. Take one day from each of the three periods, with four blessings a day as the mishnah states. Count each named service once. -/
namespace Talmud.PriestlyBlessingTimes
open Catalog

def words : List String := ["מתני׳", "בשלשה", "פרקים", "בשנה", "כהנים", "נושאין", "את", "כפיהן", "ארבע", "פעמים", "ביום", "בשחרית", "במוסף", "במנחה", "ובנעילת", "שערים", "בתעניות", "ובמעמדות", "וביום", "הכפורים"]

theorem textualCase (t : Nat) :
    ((words.drop 1).take 10 = ["בשלשה", "פרקים", "בשנה", "כהנים", "נושאין", "את", "כפיהן", "ארבע", "פעמים", "ביום"]) ∧
    (t = 4 → t + t + t = 12) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 11).take 5 = ["בשחרית", "במוסף", "במנחה", "ובנעילת", "שערים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriestlyBlessingTimes
