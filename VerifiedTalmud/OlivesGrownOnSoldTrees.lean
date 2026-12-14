import VerifiedTalmud.Catalog
/-! 100b:23–24. The input counts quarter-logs of oil per se’a of olives; below one they belong to the holder of the trees. Each claims his own contribution, “my olives grew”, “my land grew them”, so they divide. -/
namespace Talmud.OlivesGrownOnSoldTrees
open Catalog

def paragraph23 : List String := ["מתני׳", "המוכר", "זיתיו", "לעצים", "ועשו", "פחות", "מרביעית", "לסאה", "הרי", "אלו", "של", "בעל", "הזיתים"]
def paragraph24 : List String := ["עשו", "רביעית", "לסאה", "זה", "אומר", "זיתי", "גדלו", "וזה", "אומר", "ארצי", "גדלה", "יחלוקו"]

def words : List String := paragraph23 ++ paragraph24
abbrev toTreeHolder (quarterLogsPerSea : Nat) : Bool := decide (quarterLogsPerSea < 1)
abbrev divided (quarterLogsPerSea : Nat) : Bool := decide (quarterLogsPerSea ≥ 1)

theorem textualCase  :
    ((words.drop 4).take 4 = ["ועשו", "פחות", "מרביעית", "לסאה"]) ∧
    (toTreeHolder 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["זיתי", "גדלו", "וזה", "אומר", "ארצי", "גדלה", "יחלוקו"]) ∧
    (divided 1 = true ∧ toTreeHolder 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OlivesGrownOnSoldTrees
