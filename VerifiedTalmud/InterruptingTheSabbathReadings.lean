import VerifiedTalmud.Catalog
/-! 30a:13–15. The first flag marks the view that the Sabbaths are not interrupted, and the second a New Moon on Friday. For a weekday all read early. Shmuel answers the inference by emending the teaching. Rabbi Shimon ben Elazar limits his view to a New Moon that falls on Friday. His first name is abbreviated in the text. -/
namespace Talmud.InterruptingTheSabbathReadings
open Catalog

def paragraph13 : List String := ["ת\"ש", "איזו", "היא", "שבת", "ראשונה", "כל", "שחל", "ר\"ח", "אדר", "להיות", "בתוכה", "ואפילו", "בערב", "שבת", "מאי", "לאו", "אפילו", "בע\"ש", "דומיא", "דתוכה", "מה", "תוכה", "מקדימין", "אף", "ע\"ש", "מקדימין"]
def paragraph14 : List String := ["אמר", "שמואל", "בה", "וכן", "תנא", "דבי", "שמואל", "בה"]
def paragraph15 : List String := ["כתנאי", "מסרגין", "לשבתות", "דברי", "ר'", "יהודה", "הנשיא", "ר\"ש", "בן", "אלעזר", "אומר", "אין", "מסרגין", "אמר", "ר\"ש", "בן", "אלעזר", "אימתי", "אני", "אומר", "אין", "מסרגין", "בזמן", "שחל", "להיות", "בע\"ש", "אבל", "בזמן", "שחל", "להיות", "בתוך", "השבת", "מקדים", "וקורא", "משבת", "שעברה", "אע\"פ", "שהוא", "שבט:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev readEarly (noInterruption fallsFriday : Bool) := !(noInterruption && fallsFriday)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 1 = ["שמואל"]) else
  if p = «rabi» then decide ((words.drop 39).take 2 = ["יהודה", "הנשיא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 42).take 5 = ["בן", "אלעזר", "אומר", "אין", "מסרגין"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 20).take 4 = ["מה", "תוכה", "מקדימין", "אף"]) ∧
    (readEarly v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 66).take 4 = ["מקדים", "וקורא", "משבת", "שעברה"]) ∧
    (readEarly true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.InterruptingTheSabbathReadings
