import VerifiedTalmud.Catalog
/-! 51b:3. Encode the kettle and pot as the two possible types. Warming distinguishes adding heat from preserving it. Hold the purpose fixed when interchanging top and bottom in the four arrangements listed. -/
namespace Talmud.VesselPairingAndPurpose
open Catalog

def words : List String := ["מניחין", "מיחם", "על", "גבי", "מיחם", "וקדרה", "על", "גבי", "קדרה", "אבל", "לא", "קדרה", "על", "גבי", "מיחם", "ומיחם", "על", "גבי", "קדרה", "וטח", "את", "פיה", "בבצק", "ולא", "בשביל", "שיחמו", "אלא", "בשביל", "שיהיו", "משומרים"]

abbrev stacking (top bottom warming : Bool) := (top == bottom) && !warming

theorem textualCase (a b w : Bool) :
    ((words.drop 0).take 9 = ["מניחין", "מיחם", "על", "גבי", "מיחם", "וקדרה", "על", "גבי", "קדרה"] ∧
     (words.drop 23).take 7 = ["ולא", "בשביל", "שיחמו", "אלא", "בשביל", "שיהיו", "משומרים"]) ∧
    (stacking a b w = true ↔ a = b ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases w <;> decide

theorem consequence (a b w : Bool) :
    ((words.drop 9).take 10 = ["אבל", "לא", "קדרה", "על", "גבי", "מיחם", "ומיחם", "על", "גבי", "קדרה"]) ∧
    (stacking a b w = stacking b a w) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases w <;> decide

end Talmud.VesselPairingAndPurpose
