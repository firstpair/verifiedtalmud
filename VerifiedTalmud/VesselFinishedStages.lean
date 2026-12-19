import VerifiedTalmud.Catalog
/-! 25b:1. The flag says whether only a lid missing. Impure. -/
namespace Talmud.VesselFinishedStages
open Catalog

def words : List String := ["לשוף", "לשבץ", "לגרר", "לכרכר", "להקיש", "בקורנס", "מחוסר", "כן", "או", "אוגן", "או", "אוזן", "טהור", "מחוסר", "כסוי", "טמא"]

abbrev impure4189 (lidOnly : Bool) : Bool := lidOnly

theorem textualCase  :
    ((words.drop 6).take 7 = ["מחוסר", "כן", "או", "אוגן", "או", "אוזן", "טהור"]) ∧
    (impure4189 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["מחוסר", "כסוי", "טמא"]) ∧
    (impure4189 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselFinishedStages
