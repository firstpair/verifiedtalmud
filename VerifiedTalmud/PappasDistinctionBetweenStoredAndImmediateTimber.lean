import VerifiedTalmud.Catalog
/-! 14b:6–9. Consider only a worker resting on the material before installation. Separate the main logs from offcuts and debris. Immediate use removes the stated concern about resting. -/
namespace Talmud.PappasDistinctionBetweenStoredAndImmediateTimber
open Catalog

def paragraph6 : List String := ["רב", "פפא", "אמר", "היינו", "טעמא", "דבונין", "בחול", "לא", "נתנה", "תורה", "למלאכי", "השרת", "אמרי", "דלמא", "בעי", "למיזגא", "וזגא", "עלייהו", "אי", "בנא", "בקודשא", "אישתכח", "דקמעיל", "בקודשא"]
def paragraph7 : List String := ["תנן", "הגזברין", "שלקחו", "את", "העצים", "מועלין", "בהן", "ואין", "מועלין", "לא", "בשיפויי", "ולא", "בנבייה"]
def paragraph8 : List String := ["ואמאי", "מועלין", "בהן", "הכא", "נמי", "ליעבד", "בחול", "אמרי", "דדלמא", "בעי", "למיזגא", "וזגא", "עליהן", "ואישתכח", "דקא", "מועל", "בקדשים"]
def paragraph9 : List String := ["א\"ר", "פפא", "אי", "בעצים", "דמכאן", "ואילך", "הכי", "נמי", "אלא", "כי", "תנן", "במתניתין", "בעצים", "דיומיה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev misuseRisk (alreadySacred rests : Bool) := alreadySacred && rests
abbrev beforeBuilding (sameDay mainWood : Bool) := sameDay && mainWood

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["רב", "פפא", "אמר", "היינו", "טעמא", "דבונין", "בחול"] ∧
     (words.drop 18).take 6 = ["אי", "בנא", "בקודשא", "אישתכח", "דקמעיל", "בקודשא"]) ∧
    ((misuseRisk true r ≠ misuseRisk false r) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 29).take 8 = ["מועלין", "בהן", "ואין", "מועלין", "לא", "בשיפויי", "ולא", "בנבייה"] ∧
     (words.drop 62).take 6 = ["אלא", "כי", "תנן", "במתניתין", "בעצים", "דיומיה"]) ∧
    (beforeBuilding d w = true ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.PappasDistinctionBetweenStoredAndImmediateTimber
