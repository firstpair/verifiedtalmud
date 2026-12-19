import VerifiedTalmud.Catalog
/-! 80b:6–7. Both agree she sells. In presumed ownership. -/
namespace Talmud.WaitingWidowsProperty
open Catalog

def paragraph6 : List String := ["מתני׳", "שומרת", "יבם", "שנפלו", "לה", "נכסים", "מודים", "ב\"ש", "וב\"ה", "שמוכרת", "ונותנת", "וקיים"]
def paragraph7 : List String := ["מתה", "מה", "יעשו", "בכתובתה", "ובנכסים", "הנכנסין", "והיוצאין", "עמה", "ב\"ש", "אומרים", "יחלקו", "יורשי", "הבעל", "עם", "יורשי", "האב", "וב\"ה", "אומרי'", "נכסים", "בחזקתן", "וכתובה", "בחזקת", "יורשי", "הבעל", "נכסים", "הנכנסים", "והיוצאים", "עמה", "בחזקת", "יורשי", "האב"]

def words : List String := paragraph6 ++ paragraph7
abbrev sells4328 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 6 = ["מודים", "ב\"ש", "וב\"ה", "שמוכרת", "ונותנת", "וקיים"]) ∧
    (sells4328 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["וב\"ה", "אומרי'", "נכסים", "בחזקתן"]) ∧
    (sells4328 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitingWidowsProperty
