import VerifiedTalmud.Catalog
/-! 19a:21. Number shades with 5 for the black of ḥeret and higher for deeper. Kohl is shade 4, lighter than ḥeret, so it is pure. -/
namespace Talmud.BlackBloodDepth
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "שחור", "כחרת", "עמוק", "מכן", "טמא", "דיהה", "אפי'", "ככחול", "טהור", "ושחור", "זה", "לא", "מתחלתו", "הוא", "משחיר", "אלא", "כשנעקר", "הוא", "משחיר", "משל", "לדם", "מכה", "לכשנעקר", "הוא", "משחיר"]

abbrev impure2353 (shade : Nat) : Bool := shade ≥ 5

theorem textualCase  :
    ((words.drop 3).take 5 = ["שחור", "כחרת", "עמוק", "מכן", "טמא"]) ∧
    (impure2353 5 = true ∧ impure2353 6 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["דיהה", "אפי'", "ככחול", "טהור"]) ∧
    (impure2353 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlackBloodDepth
