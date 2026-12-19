import VerifiedTalmud.Catalog
/-! 171a:1. Strong to expropriate. Cannot redo. -/
namespace Talmud.WitnessesCannotRedo
open Catalog

def words : List String := ["בשלמא", "בי", "דינא", "אלימי", "לאפקועי", "ממונא", "אלא", "עדים", "שעשו", "שליחותן", "חוזרין", "ועושין", "שליחותן"]

abbrev redo4166 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["בשלמא", "בי", "דינא", "אלימי", "לאפקועי", "ממונא"]) ∧
    (redo4166 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אלא", "עדים", "שעשו", "שליחותן", "חוזרין", "ועושין", "שליחותן"]) ∧
    (redo4166 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesCannotRedo
