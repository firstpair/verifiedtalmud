import VerifiedTalmud.Catalog
/-! 64b:18–19. Intents are 0 silence, 1 beyond its time, 2 outside its place. Pinching in silence with draining beyond time, pinching beyond time with draining in silence, or both beyond time: the permitting factor was offered properly, so the offering is piggul. Any intent of outside its place in pinching or in draining means the permitting factor was not offered properly, so there is no piggul. -/
namespace Talmud.PermittingFactorOfTheBirdOffering
open Catalog

def paragraph18 : List String := ["כיצד", "קרב", "המתיר", "כמצותו", "מלק", "בשתיקה", "ומיצה", "הדם", "חוץ", "לזמנו", "או", "שמלק", "חוץ", "לזמנו", "ומיצה", "הדם", "בשתיקה", "או", "שמלק", "ומיצה", "הדם", "חוץ", "לזמנו", "זהו", "שקרב", "המתיר", "כמצותו"]
def paragraph19 : List String := ["כיצד", "לא", "קרב", "המתיר", "כמצותו", "מלק", "חוץ", "למקומו", "מיצה", "הדם", "חוץ", "לזמנו", "או", "שמלק", "חוץ", "לזמנו", "ומיצה", "הדם", "חוץ", "למקומו", "או", "שמלק", "ומיצה", "הדם", "חוץ", "למקומו"]

def words : List String := paragraph18 ++ paragraph19
abbrev proper (pinch drain : Nat) : Bool := decide (pinch ≠ 2) && decide (drain ≠ 2)

theorem textualCase  :
    ((words.drop 23).take 4 = ["זהו", "שקרב", "המתיר", "כמצותו"]) ∧
    (proper 0 1 = true ∧ proper 1 0 = true ∧ proper 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["כיצד", "לא", "קרב", "המתיר", "כמצותו"]) ∧
    (proper 2 1 = false ∧ proper 1 2 = false ∧ proper 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittingFactorOfTheBirdOffering
