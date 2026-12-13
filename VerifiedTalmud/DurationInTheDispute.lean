import VerifiedTalmud.Catalog
/-! 72a:8. Compare the two accounts only at stages within the process. -/
namespace Talmud.DurationInTheDispute
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אהא", "א\"ר", "שמעון", "משום", "דרבי", "לוי", "סבא", "אינה", "לשחיטה", "אלא", "לבסוף", "ור'", "יוחנן", "אמר", "ישנה", "לשחיטה", "מתחילה", "ועד", "סוף", "א\"ל", "רב", "חביבי", "מחוזנאה", "לרב", "אשי", "לימא", "קסבר", "רבי", "יוחנן", "חולין", "שנשחטו", "בעזרה", "לאו", "דאורייתא"]

def named (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false
def counts (whole finalStage : Bool) := whole || finalStage

theorem converge (w : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 10).take 4 = ["אינה", "לשחיטה", "אלא", "לבסוף"] ∧
    (words.drop 19).take 3 = ["מתחילה", "ועד", "סוף"] ∧
    (counts w true = true) := by
  cases w <;> decide

theorem diverge (f : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 17).take 5 = ["ישנה", "לשחיטה", "מתחילה", "ועד", "סוף"] ∧
    (counts true f ≠ counts false f ↔ f = false) := by
  cases f <;> decide

end Talmud.DurationInTheDispute
