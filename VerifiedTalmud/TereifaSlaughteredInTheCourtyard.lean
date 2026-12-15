import VerifiedTalmud.Catalog
/-! 85b:8–9. The first flag marks Rabbi Shimon’s view, the second the Sages’. Rabbi Shimon permits benefit from it and the Sages forbid it. ר"ש in a baraita is shimon-bar-yochai. The first flag marks Rabbi Abba’s teaching that the slaughter still purifies from carcass impurity, the second that benefit is permitted. Without it one might infer from Rabbi Shimon that it is no slaughter at all and does not purify. -/
namespace Talmud.TereifaSlaughteredInTheCourtyard
open Catalog

def paragraph8 : List String := ["לא", "צריכא", "לשוחט", "את", "הטרפה", "והיא", "חולין", "בעזרה", "דתניא", "השוחט", "את", "הטרפה", "וכן", "השוחט", "ונמצאת", "טריפה", "זה", "וזה", "חולין", "בעזרה", "ר\"ש", "מתיר", "בהנאה", "וחכמים", "אוסרין"]
def paragraph9 : List String := ["סד\"א", "הואיל", "וא\"ר", "שמעון", "מותר", "בהנאה", "אלמא", "לאו", "שחיטה", "היא", "כלל", "אימא", "מידי", "נבלה", "נמי", "לא", "מטהרה", "קמ\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev benefitAllowed (rShimon sages : Bool) : Bool := rShimon && !sages
abbrev purifiesFromCarcass (taught benefitPermitted : Bool) : Bool := taught || !benefitPermitted

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 1 = ["שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 4 = ["זה", "וזה", "חולין", "בעזרה"]) ∧
    (benefitAllowed true false = true ∧ benefitAllowed r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 7 = ["מותר", "בהנאה", "אלמא", "לאו", "שחיטה", "היא", "כלל"]) ∧
    (purifiesFromCarcass true b = true ∧ purifiesFromCarcass false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TereifaSlaughteredInTheCourtyard
