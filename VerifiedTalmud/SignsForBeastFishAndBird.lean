import VerifiedTalmud.Catalog
/-! 27b:10. The number is the place of creation: 0 dry land, 1 water, 2 mud. Animals from dry land need two signs cut, fish from the water none. With the same coding: birds, created from the marshy mud between land and water, need one sign, between the two. Rav Shmuel of Cappadocia adds that birds have scales on their legs like fish; he has no catalog entry and is not named. -/
namespace Talmud.SignsForBeastFishAndBird
open Catalog

def words : List String := ["דרש", "עובר", "גלילאה", "בהמה", "שנבראת", "מן", "היבשה", "הכשרה", "בשני", "סימנים", "דגים", "שנבראו", "מן", "המים", "הכשירן", "בולא", "כלום", "עוף", "שנברא", "מן", "הרקק", "הכשרו", "בסימן", "אחד", "אמר", "רב", "שמואל", "קפוטקאה", "תדע", "שהרי", "עופות", "יש", "להן", "קשקשת", "ברגליהם", "כדגים:"]

abbrev signs (origin : Nat) : Nat := if origin = 0 then 2 else if origin = 1 then 0 else 1

theorem textualCase  :
    ((words.drop 3).take 14 = ["בהמה", "שנבראת", "מן", "היבשה", "הכשרה", "בשני", "סימנים", "דגים", "שנבראו", "מן", "המים", "הכשירן", "בולא", "כלום"]) ∧
    (signs 0 = 2 ∧ signs 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["עוף", "שנברא", "מן", "הרקק", "הכשרו", "בסימן", "אחד"]) ∧
    (signs 2 = 1 ∧ signs 2 = (signs 0 + signs 1) / 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsForBeastFishAndBird
