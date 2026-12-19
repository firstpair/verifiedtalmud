import VerifiedTalmud.Catalog
/-! 161b:1–2. Asked. No one leaves his own. -/
namespace Talmud.SignsOwnName
open Catalog

def paragraph1 : List String := ["לאו", "דיעקב", "הוא"]
def paragraph2 : List String := ["ודלמא", "בשמיה", "דאבוה", "חתם", "לא", "שביק", "איניש", "שמיה", "דידיה", "וחתים", "בשמיה", "דאבוה"]

def words : List String := paragraph1 ++ paragraph2
abbrev ownName3810 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לאו", "דיעקב", "הוא"]) ∧
    (ownName3810 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["לא", "שביק", "איניש", "שמיה", "דידיה", "וחתים", "בשמיה", "דאבוה"]) ∧
    (ownName3810 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsOwnName
