import VerifiedTalmud.Catalog
/-! 17b:7. Only wealth available when the offering is brought enters this model. Treat the expected inheritance as pending. Compare the resource bases alone. The units are dinars and the amount need not set the actual offering cost. -/
namespace Talmud.PresentMeansAndTheShipAtSea
open Catalog

def words : List String := ["אבל", "בקרבנות", "אינו", "כן", "אפי'", "מת", "אביו", "והניח", "לו", "ריבוא", "או", "ספינתו", "בים", "ובאה", "לו", "ברבואות", "אין", "להקדש", "בה", "כלום:"]

abbrev assessed (present _pending : Nat) := present

theorem textualCase (n : Nat) :
    ((words.drop 0).take 10 = ["אבל", "בקרבנות", "אינו", "כן", "אפי'", "מת", "אביו", "והניח", "לו", "ריבוא"]) ∧
    (assessed n 10000 = assessed n 0) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n cargo : Nat) :
    ((words.drop 10).take 10 = ["או", "ספינתו", "בים", "ובאה", "לו", "ברבואות", "אין", "להקדש", "בה", "כלום:"]) ∧
    (assessed n cargo < assessed (n+cargo) 0 ↔ 0 < cargo) := by
  refine ⟨by decide, ?_⟩
  unfold assessed; omega

end Talmud.PresentMeansAndTheShipAtSea
