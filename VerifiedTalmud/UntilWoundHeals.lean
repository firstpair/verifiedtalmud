import VerifiedTalmud.Catalog
/-! 11b:4. Four nights. Until healed. -/
namespace Talmud.UntilWoundHeals
open Catalog

def words : List String := ["ומשמשת", "בעדים", "וכו'", "תנן", "התם", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "ונשאת", "ב\"ש", "אומרים", "נותנין", "לה", "ארבע", "לילות", "וב\"ה", "אומרים", "עד", "שתחיה", "המכה"]

abbrev nights5108 : Nat := 4

theorem textualCase  :
    ((words.drop 11).take 6 = ["ב\"ש", "אומרים", "נותנין", "לה", "ארבע", "לילות"]) ∧
    (nights5108 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["וב\"ה", "אומרים", "עד", "שתחיה", "המכה"]) ∧
    (nights5108 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilWoundHeals
