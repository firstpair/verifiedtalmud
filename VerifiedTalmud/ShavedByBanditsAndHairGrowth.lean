import VerifiedTalmud.Catalog
/-! 39a:3–5. The flag says he was shaved, even by bandits; the number counts the days already observed. An unspecified naziriteship lasts thirty days, and shaving negates thirty. The first flag says hair grows from the bottom; the second that enough hair was left to bend to the root. If it grows from the bottom the naziriteship hair was removed and he must add days; if from the top the consecrated hair remains. -/
namespace Talmud.ShavedByBanditsAndHairGrowth
open Catalog

def paragraph3 : List String := ["מתני׳", "סתם", "נזירות", "ל'", "יום", "גילח", "או", "שגילחוהו", "לסטים", "סותר", "ל'", "יום", "נזיר", "שגילח", "בין", "בזוג", "בין", "בתער", "או", "שסיפסף", "כל", "שהוא", "חייב:"]
def paragraph4 : List String := ["גמ׳", "איבעיא", "להו", "האי", "מזיא", "מלתחת", "רבי", "או", "מלעיל", "למאי", "נפקא", "מינה", "לנזיר", "שגילחוהו", "ליסטים", "ושיירו", "בו", "כדי", "לכוף", "ראשו", "לעיקרו"]
def paragraph5 : List String := ["אי", "אמרת", "מלתחת", "רבי", "נזירות", "הא", "שקליה", "אלא", "אי", "אמרת", "מלעיל", "רבי", "מאי", "דאקדיש", "הא", "קאים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev daysNegated (shaved : Bool) (daysCounted : Nat) : Nat := if shaved then min daysCounted 30 else 0
abbrev mustAddDays (growsFromBottom leftEnoughToBend : Bool) : Bool := !leftEnoughToBend || growsFromBottom

theorem textualCase  :
    ((words.drop 1).take 4 = ["סתם", "נזירות", "ל'", "יום"]) ∧
    (daysNegated true 30 = 30 ∧ daysNegated true 45 = 30 ∧ daysNegated false 20 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 44).take 7 = ["אי", "אמרת", "מלתחת", "רבי", "נזירות", "הא", "שקליה"]) ∧
    (mustAddDays true l = true ∧ mustAddDays false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShavedByBanditsAndHairGrowth
