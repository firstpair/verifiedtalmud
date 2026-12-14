import VerifiedTalmud.Catalog
/-! 57b:16–17. A true flag places the stain on her body and a false flag on her garment. Split her days into impure and pure. This follows the reading proposed in the second paragraph. -/
namespace Talmud.BodyOrGarmentDoubt
open Catalog

def paragraph16 : List String := ["תא", "שמע", "נמצאת", "אתה", "אומר", "ג'", "ספקות", "באשה", "על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא", "על", "חלוקה", "ספק", "טמא", "ספק", "טהור", "טהור", "ובמגעות", "ובהיסטות", "הלך", "אחר", "הרוב"]
def paragraph17 : List String := ["מאי", "הלך", "אחר", "הרוב", "לאו", "אם", "רוב", "ימיה", "טמאין", "טמאה", "ואע\"ג", "דלא", "ארגשה"]

def words : List String := paragraph16 ++ paragraph17
abbrev doubtImpure (onBody : Bool) := onBody

theorem textualCase (b : Bool) :
    ((words.drop 8).take 14 = ["על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא", "על", "חלוקה", "ספק", "טמא", "ספק", "טהור", "טהור"]) ∧
    (doubtImpure b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (i p d : Nat) :
    ((words.drop 32).take 5 = ["אם", "רוב", "ימיה", "טמאין", "טמאה"]) ∧
    (i + p = d → 2*i > d → i > p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BodyOrGarmentDoubt
