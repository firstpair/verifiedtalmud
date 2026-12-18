import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 72a:8. Compare the two accounts only at stages within the process. -/
namespace Talmud.DurationInTheDispute
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אהא", "א\"ר", "שמעון", "משום", "דרבי", "לוי", "סבא", "אינה", "לשחיטה", "אלא", "לבסוף", "ור'", "יוחנן", "אמר", "ישנה", "לשחיטה", "מתחילה", "ועד", "סוף", "א\"ל", "רב", "חביבי", "מחוזנאה", "לרב", "אשי", "לימא", "קסבר", "רבי", "יוחנן", "חולין", "שנשחטו", "בעזרה", "לאו", "דאורייתא"]

def named (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false
def counts (whole finalStage : Bool) := whole || finalStage


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["א\"ר", "שמעון"]) else
  if p = «levi-sava» then decide ((words.drop 7).take 3 = ["דרבי", "לוי", "סבא"]) else
  if p = «rav-havivi-of-mehoza» then decide ((words.drop 23).take 3 = ["רב", "חביבי", "מחוזנאה"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 2 = ["לרב", "אשי"]) else
  false

theorem converge (w : Bool) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «levi-sava» = true ∧
     participant «rav-havivi-of-mehoza» = true ∧
     participant «rav-ashi» = true) ∧
    (named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 10).take 4 = ["אינה", "לשחיטה", "אלא", "לבסוף"] ∧
    (words.drop 19).take 3 = ["מתחילה", "ועד", "סוף"] ∧
    (counts w true = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem diverge (f : Bool) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «levi-sava» = true ∧
     participant «rav-havivi-of-mehoza» = true ∧
     participant «rav-ashi» = true) ∧
    (named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 17).take 5 = ["ישנה", "לשחיטה", "מתחילה", "ועד", "סוף"] ∧
    (counts true f ≠ counts false f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DurationInTheDispute
