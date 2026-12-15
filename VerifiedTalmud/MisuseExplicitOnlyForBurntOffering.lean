import VerifiedTalmud.Catalog
/-! 32b:4–5. 0 marks an explicit verse, 1 a derivation. Only for the burnt offering is misuse explicit; for the sin and guilt offerings it is derived from Rabbi’s teaching. The first flag marks sacrificial portions, the second offerings of lesser sanctity. Rabbi includes the portions of lesser offerings in misuse. -/
namespace Talmud.MisuseExplicitOnlyForBurntOffering
open Catalog

def paragraph4 : List String := ["וליטעמיך", "הא", "דא\"ר", "ינאי", "אין", "מעילה", "מפורשת", "מן", "התורה", "אלא", "בעולה", "בלבד", "שנא'", "(ויקרא", "ה,", "טו)", "נפש", "כי", "תמעול", "מעל", "וחטאה", "בשגגה", "מקדשי", "ה'", "המיוחדין", "לה'", "אבל", "חטאת", "ואשם", "לא", "נפקא", "אלא", "מדרבי"]
def paragraph5 : List String := ["דתניא", "רבי", "אומר", "(ויקרא", "ג,", "טז)", "כל", "חלב", "לה'", "לרבות", "אימורי", "קדשים", "קלים", "למעילה"]

def words : List String := paragraph4 ++ paragraph5
abbrev misuseSource (burnt : Bool) : Nat := if burnt then 0 else 1
abbrev misuseApplies (sacrificialPortions lesserSanctity : Bool) : Bool := sacrificialPortions || !lesserSanctity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["דא\"ר", "ינאי"]) else
  if p = «rabi» then decide ((words.drop 34).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 8 = ["אין", "מעילה", "מפורשת", "מן", "התורה", "אלא", "בעולה", "בלבד"]) ∧
    (misuseSource true = 0 ∧ misuseSource false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 42).take 5 = ["לרבות", "אימורי", "קדשים", "קלים", "למעילה"]) ∧
    (misuseApplies true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MisuseExplicitOnlyForBurntOffering
