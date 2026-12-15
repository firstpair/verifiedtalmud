import VerifiedTalmud.Catalog
/-! 14b:7–8. Compare opening fully with opening slightly under the general schedule. Set aside special entrances. The Monday door is partly opened and the Thursday opening is full in honor of Shabbat. -/
namespace Talmud.TwoReadingsOfThursdayOpening
open Catalog

def paragraph7 : List String := ["בשני", "מטין", "עם", "חשיכה", "ובחמישי", "כל", "היום", "מפני", "כבוד", "השבת:", "איבעיא", "להו", "היכי", "קתני", "בב'", "מטין", "עם", "חשיכה", "ובה'", "כל", "היום", "מפני", "כבוד", "השבת", "או", "דילמא", "בשני", "מטין", "ובחמישי", "פותחין", "כל", "היום", "כולו"]
def paragraph8 : List String := ["תא", "שמע", "דתניא", "בשני", "מטין", "עד", "הערב", "ובחמישי", "פותחין", "כל", "היום", "כולו", "מפני", "כבוד", "השבת", "היו", "לו", "שני", "פתחים", "פותח", "אחד", "ונועל", "אחד", "היה", "לו", "אצטבא", "כנגד", "פתחו", "פותח", "כדרכו", "ואינו", "חושש:"]

def words : List String := paragraph7 ++ paragraph8
abbrev fullOpening (secondReading thursday : Bool) := secondReading && thursday

theorem textualCase (t : Bool) :
    ((words.drop 24).take 9 = ["או", "דילמא", "בשני", "מטין", "ובחמישי", "פותחין", "כל", "היום", "כולו"]) ∧
    (fullOpening false t ≠ fullOpening true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    ((words.drop 36).take 12 = ["בשני", "מטין", "עד", "הערב", "ובחמישי", "פותחין", "כל", "היום", "כולו", "מפני", "כבוד", "השבת"]) ∧
    ((fullOpening r false = false ∧ fullOpening r true = true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoReadingsOfThursdayOpening
