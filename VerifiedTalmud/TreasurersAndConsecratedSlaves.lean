import VerifiedTalmud.Catalog
/-! 38b:14–15. If only their value were consecrated, the treasurers would have no role in freeing them. The first flag is consecration; the second that only the value was consecrated. Rabbi says the slave may pay his own value and go free, as if he were sold to himself; that fits only if his body was consecrated. Plain Rabbi is taken to be Rabbi Yehuda HaNasi. -/
namespace Talmud.TreasurersAndConsecratedSlaves
open Catalog

def paragraph14 : List String := ["א\"ה", "אין", "הגזברים", "רשאין", "להוציאן", "לחירות", "גזברים", "מאי", "עבידתייהו"]
def paragraph15 : List String := ["ותו", "אבל", "מוכרין", "אותן", "לאחרים", "ואחרים", "מוציאין", "אותן", "לחירות", "אחרים", "מאי", "עבידתייהו", "ותו", "רבי", "אומר", "אומר", "אני", "אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא", "מפני", "שהוא", "כמוכרו", "לו", "ואי", "לדמי", "מאי", "מפני", "שהוא", "כמוכרו", "לו"]

def words : List String := paragraph14 ++ paragraph15
abbrev bodyConsecrated (consecrates forValue : Bool) := consecrates && !forValue

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 21).take 3 = ["ותו", "רבי", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 5 = ["אין", "הגזברים", "רשאין", "להוציאן", "לחירות"]) ∧
    (bodyConsecrated c true = false ∧ bodyConsecrated true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 26).take 6 = ["אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא"]) ∧
    (bodyConsecrated c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TreasurersAndConsecratedSlaves
