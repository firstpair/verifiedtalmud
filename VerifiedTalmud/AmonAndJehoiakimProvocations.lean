import VerifiedTalmud.Catalog
/-! 103b:11–12. Each flag stands for one of the two explanations. The paragraph does not assign them to their authors. The flag records possession of the gold he names. This encodes the boast, not a claim about the world. -/
namespace Talmud.AmonAndJehoiakimProvocations
open Catalog

def paragraph11 : List String := ["אמון", "בא", "על", "אמו", "שנאמר", "(דברי", "הימים", "ב", "לג,", "כג)", "כי", "הוא", "אמון", "הרבה", "אשמה", "רבי", "יוחנן", "ור\"א", "חד", "אמר", "ששרף", "את", "התורה", "וחד", "אמר", "שבא", "על", "אמו", "אמרה", "לו", "אמו", "כלום", "יש", "לך", "הנאה", "ממקום", "שיצאת", "ממנו", "א\"ל", "כלום", "אני", "עושה", "אלא", "להכעיס", "את", "בוראי"]
def paragraph12 : List String := ["כי", "אתא", "יהויקים", "אמר", "קמאי", "לא", "ידעי", "לארגוזי", "כלום", "אנו", "צריכין", "אלא", "לאורו", "יש", "לנו", "זהב", "פרויים", "שאנו", "משתמשין", "בו", "יטול", "אורו", "אמרו", "לו", "והלא", "כסף", "וזהב", "שלו", "הוא", "שנאמר", "(חגי", "ב,", "ח)", "לי", "הכסף", "ולי", "הזהב", "נאם", "ה'", "צבאות", "אמר", "להם", "כבר", "נתנו", "לנו", "שנאמר", "(תהלים", "קטו,", "טז)", "השמים", "שמים", "לה'", "והארץ", "נתן", "לבני", "האדם"]

def words : List String := paragraph11 ++ paragraph12
abbrev charged (burned incest : Bool) := burned || incest
abbrev needsLight (hasGold : Bool) := !hasGold

def inPassage (p : Person) : Bool :=
  if p = «amon» then decide ((words.drop 0).take 2 = ["אמון", "בא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «jehoiakim» then decide ((words.drop 48).take 1 = ["יהויקים"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «amon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jehoiakim» = true ∧
     (words.drop 18).take 10 = ["חד", "אמר", "ששרף", "את", "התורה", "וחד", "אמר", "שבא", "על", "אמו"]) ∧
    (charged a b = true ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «amon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jehoiakim» = true ∧
     (words.drop 59).take 9 = ["יש", "לנו", "זהב", "פרויים", "שאנו", "משתמשין", "בו", "יטול", "אורו"]) ∧
    (needsLight g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AmonAndJehoiakimProvocations
