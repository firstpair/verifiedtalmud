import VerifiedTalmud.Catalog
/-! 43a:6. The flag says whether the dependent is his daughter. He wants her to live in comfort. -/
namespace Talmud.WidowAndDaughterInComfort
open Catalog

def words : List String := ["מי", "דמי", "אלמנתו", "לא", "ניחא", "ליה", "בהרווחה", "בתו", "ניחא", "ליה", "בהרווחה"]

abbrev comfort2525 (daughter : Bool) : Bool := daughter

theorem textualCase  :
    ((words.drop 0).take 7 = ["מי", "דמי", "אלמנתו", "לא", "ניחא", "ליה", "בהרווחה"]) ∧
    (comfort2525 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["בתו", "ניחא", "ליה", "בהרווחה"]) ∧
    (comfort2525 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowAndDaughterInComfort
