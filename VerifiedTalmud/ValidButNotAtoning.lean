import VerifiedTalmud.Catalog
/-! 5a:2–5. An offering that is valid yet does not atone. The flag marks the burnt offering; the sin offering is not brought. The respondent is left unnamed because the name is abbreviated. -/
namespace Talmud.ValidButNotAtoning
open Catalog

def paragraph2 : List String := ["רמי", "ריש", "לקיש", "על", "מעוהי", "בי", "מדרשא", "ומקשי", "אם", "כשרים", "הם", "ירצו", "ואם", "אין", "מרצין", "למה", "באין"]
def paragraph3 : List String := ["אמר", "לו", "ר'", "אליעזר", "מצינו", "בבאין", "לאחר", "מיתה", "שהן", "כשרין", "ואין", "מרצין", "דתנן", "האשה", "שהביאה", "חטאתה", "ומתה", "יביאו", "יורשין", "עולתה", "עולתה", "ומתה", "לא", "יביאו", "יורשין", "חטאתה"]
def paragraph4 : List String := ["א\"ל", "מודינא", "לך", "בעולה", "דאתיא", "לאחר", "מיתה", "אשם", "דלא", "אתי", "לאחר", "מיתה", "מנלן"]
def paragraph5 : List String := ["א\"ל", "הרי", "מחלוקתך", "בצידו", "רבי", "אליעזר", "אומר", "אף", "האשם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev puzzling (valid atones : Bool) := valid && !atones
abbrev heirsBring (burntOffering : Bool) := burntOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 60).take 5 = ["רבי", "אליעזר", "אומר", "אף", "האשם"]) else
  false

theorem textualCase (v a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 9 = ["אם", "כשרים", "הם", "ירצו", "ואם", "אין", "מרצין", "למה", "באין"]) ∧
    (puzzling v a = true ↔ v = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 6 = ["עולתה", "ומתה", "לא", "יביאו", "יורשין", "חטאתה"]) ∧
    (heirsBring o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ValidButNotAtoning
