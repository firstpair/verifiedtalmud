import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 132a:3–5. The flags mark a matter of the whole life and a matter of one limb. Circumcision concerns one limb and overrides Shabbat. This is the objection to Ulla’s statement that circumcision overrides Shabbat by tradition. -/
namespace Talmud.NoInferenceFromTradition
open Catalog

def paragraph3 : List String := ["ע\"כ", "לא", "פליגי", "רבנן", "עליה", "אלא", "במכשירי", "מילה", "אבל", "מילה", "גופה", "דברי", "הכל", "דוחה", "שבת", "מנלן", "אמר", "עולא", "הלכה", "וכן", "אמר", "רבי", "יצחק", "הלכה"]
def paragraph4 : List String := ["מיתיבי", "מניין", "לפיקוח", "נפש", "שדוחה", "את", "השבת", "רבי", "אלעזר", "בן", "עזריה", "אומר", "מה", "מילה", "שהיא", "אחת", "מאיבריו", "של", "אדם", "דוחה", "את", "השבת", "קל", "וחומר", "לפיקוח", "נפש", "שדוחה", "את", "השבת"]
def paragraph5 : List String := ["ואי", "סלקא", "דעתך", "הלכה", "קל", "וחומר", "מהלכה", "מי", "אתי", "והתניא", "אמר", "לו", "רבי", "אלעזר", "(בן", "עזריה)", "עקיבא", "עצם", "כשעורה", "מטמא", "הלכה", "ורביעית", "דם", "קל", "וחומר", "ואין", "דנין", "קל", "וחומר", "מהלכה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev overridesShabbat (wholeLife oneLimb : Bool) := wholeLife || oneLimb
abbrev inferenceValid (premiseIsTradition : Bool) := !premiseIsTradition

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 17).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 32).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 69).take 1 = ["עקיבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph3.drop 21).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 10 = ["מה", "מילה", "שהיא", "אחת", "מאיבריו", "של", "אדם", "דוחה", "את", "השבת"]) ∧
    (overridesShabbat true l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 78).take 5 = ["ואין", "דנין", "קל", "וחומר", "מהלכה"]) ∧
    (inferenceValid t = true ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoInferenceFromTradition
