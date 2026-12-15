import VerifiedTalmud.Catalog
/-! 91a:13–14. Represent deterioration by a positive overrun. The original award remains fixed. This concerns the personal assessment alone. The closing question about the injuring object remains independent. -/
namespace Talmud.TheEstimateSurvivesEarlyAndLateRecovery
open Catalog

def paragraph13 : List String := ["ת\"ש", "חמשה", "דברים", "אומדין", "אותו", "ונותנין", "לו", "מיד", "ריפוי", "ושבת", "עד", "שיתרפא", "אמדוהו", "והיה", "מתנונה", "והולך", "אין", "נותנין", "לו", "אלא", "כמו", "שאמדוהו"]
def paragraph14 : List String := ["אמדוהו", "והבריא", "נותנין", "לו", "כל", "מה", "שאמדוהו", "ש\"מ", "יש", "אומד", "לנזקין", "למימד", "גברא", "כמה", "ליקצר", "מיהא", "מכה", "כמה", "לא", "מקצר", "לא", "קא", "מבעי", "לן", "דודאי", "אמדינן", "כי", "קא", "מבעיא", "לן", "למימד", "חפצא", "אי", "עביד", "האי", "נזקא", "או", "לא", "מאי"]

def words : List String := paragraph13 ++ paragraph14
abbrev award (estimate _actual : Nat) := estimate

theorem textualCase (k e : Nat) :
    ((words.drop 12).take 10 = ["אמדוהו", "והיה", "מתנונה", "והולך", "אין", "נותנין", "לו", "אלא", "כמו", "שאמדוהו"]) ∧
    (0 < k → award e (e+k) + k = e+k ∧ award e (e+k) < e+k) := by
  refine ⟨by decide, ?_⟩
  unfold award; omega

theorem consequence (a e b : Nat) :
    ((words.drop 22).take 7 = ["אמדוהו", "והבריא", "נותנין", "לו", "כל", "מה", "שאמדוהו"]) ∧
    (a < e → e < b → a < award e a ∧ award e a = award e b ∧ award e b < b) := by
  refine ⟨by decide, ?_⟩
  unfold award; omega

end Talmud.TheEstimateSurvivesEarlyAndLateRecovery
