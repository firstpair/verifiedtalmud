import VerifiedTalmud.Catalog
/-! 67a:2–3. For the examples on the ground, the first reading applies the restriction on fish without the signs only where water flows. The alternative includes still pools in the ground. Neither proposal includes the vessels in the comparison. -/
namespace Talmud.FlowingWaterOrGroundWater
open Catalog

def paragraph2 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "מים", "נובעים", "אף", "כל", "מים", "נובעים", "מאי", "רבי", "חריצין", "ונעיצין", "לאיסורא", "ומאי", "מיעט", "בורות", "שיחין", "ומערות", "להתירא"]
def paragraph3 : List String := ["ואימא", "מה", "הפרט", "מפורש", "מים", "גדלין", "על", "גבי", "קרקע", "אף", "כל", "מים", "גדלין", "על", "גבי", "קרקע", "ומאי", "רבי", "אפי'", "בורות", "שיחין", "ומערות", "לאיסורא", "ומאי", "מיעט", "מיעט", "כלים"]

def words : List String := paragraph2 ++ paragraph3
abbrev included164 (groundReading onGround flows : Bool) := onGround && (groundReading || flows)

theorem textualCase (f : Bool) :
    ((words.drop 12).take 6 = ["מים", "נובעים", "אף", "כל", "מים", "נובעים"] ∧
     (words.drop 25).take 4 = ["בורות", "שיחין", "ומערות", "להתירא"]) ∧
    (included164 false true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g f : Bool) :
    ((words.drop 29).take 9 = ["ואימא", "מה", "הפרט", "מפורש", "מים", "גדלין", "על", "גבי", "קרקע"] ∧
     (words.drop 54).take 2 = ["מיעט", "כלים"]) ∧
    (included164 true g f ≠ included164 false g f ↔ g = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

end Talmud.FlowingWaterOrGroundWater
