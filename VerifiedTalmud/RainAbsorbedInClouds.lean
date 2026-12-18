import VerifiedTalmud.Catalog
/-! 45b:21–22. The proposed inference treats the water as independently present in the clouds. Absorption defeats the inference. The answer leaves the general question about limits open. -/
namespace Talmud.RainAbsorbedInClouds
open Catalog

def paragraph21 : List String := ["וליקני", "שביתה", "בעבים", "תיפשוט", "מינה", "דאין", "תחומין", "למעלה", "מי'", "דאי", "יש", "תחומין", "ליקני", "שביתה", "בעבים"]
def paragraph22 : List String := ["לעולם", "אימא", "לך", "יש", "תחומין", "ומיא", "בעיבא", "מיבלע", "בליעי"]

def words : List String := paragraph21 ++ paragraph22
abbrev residence2050 (limits absorbed : Bool) := limits && !absorbed

theorem textualCase (l : Bool) :
    ((words.drop 9).take 6 = ["דאי", "יש", "תחומין", "ליקני", "שביתה", "בעבים"]) ∧
    (residence2050 l false = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l a : Bool) :
    ((words.drop 18).take 6 = ["יש", "תחומין", "ומיא", "בעיבא", "מיבלע", "בליעי"]) ∧
    (residence2050 l a = false ∧ l = true ↔ l = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

end Talmud.RainAbsorbedInClouds
