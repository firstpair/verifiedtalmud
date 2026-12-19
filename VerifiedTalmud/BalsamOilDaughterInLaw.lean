import VerifiedTalmud.Catalog
/-! 26a:2. Adorned. Fire consumed. -/
namespace Talmud.BalsamOilDaughterInLaw
open Catalog

def words : List String := ["ההיא", "חמתא", "דהות", "סניאה", "לה", "לכלתה", "אמרה", "לה", "זיל", "איקשיט", "במשחא", "דאפרסמא", "אזלא", "איקשיט", "כי", "אתת", "אמרה", "לה", "זיל", "איתלי", "שרגא", "אזלא", "אתלא", "שרגא", "אינפח", "בה", "נורא", "ואכלתה:"]

abbrev burned4967 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["זיל", "איקשיט", "במשחא", "דאפרסמא"]) ∧
    (burned4967 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["אינפח", "בה", "נורא", "ואכלתה:"]) ∧
    (burned4967 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalsamOilDaughterInLaw
