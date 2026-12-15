import VerifiedTalmud.Catalog
/-! 117a:2–3. Flags denote otherwise eligible members of the departure and entry cohorts. Count before any redistribution through ancestors. Compare an eligible entrant born later with a departed ancestor who died before entry. Under Yonatan the transfer starts on the entrant side. -/
namespace Talmud.TwoCohortsInTheLandDivision
open Catalog

def paragraph2 : List String := ["דתניא", "ר'", "יאשיה", "אומר", "ליוצאי", "מצרים", "נתחלקה", "הארץ", "שנא'", "(במדבר", "כו,", "נה)", "לשמות", "מטות", "אבותם", "ינחלו", "אלא", "מה", "אני", "מקיים", "(במדבר", "כו,", "נג)", "לאלה", "תחלק", "הארץ", "בנחלה", "לאלה", "כאלה", "להוציא", "את", "הטפלים"]
def paragraph3 : List String := ["ר'", "יונתן", "אומר", "לבאי", "הארץ", "נתחלקה", "הארץ", "שנאמר", "לאלה", "תחלק", "הארץ", "בנחלה", "אלא", "מה", "אני", "מקיים", "לשמות", "מטות", "אבותם", "ינחלו", "משונה", "נחלה", "זו", "מכל", "נחלות", "שבעולם", "שכל", "נחלות", "שבעולם", "חיין", "יורשין", "מתים", "וכאן", "מתים", "יורשין", "חיין"]

def words : List String := paragraph2 ++ paragraph3
abbrev initialShare (yonatan departed entered : Bool) := if yonatan then entered else departed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 1).take 2 = ["ר'", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 32).take 2 = ["ר'", "יונתן"]) else
  false

theorem textualCase (d e : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 1).take 7 = ["ר'", "יאשיה", "אומר", "ליוצאי", "מצרים", "נתחלקה", "הארץ"] ∧
     (words.drop 32).take 7 = ["ר'", "יונתן", "אומר", "לבאי", "הארץ", "נתחלקה", "הארץ"]) ∧
    (initialShare true d e ≠ initialShare false d e ↔ d ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 35).take 4 = ["לבאי", "הארץ", "נתחלקה", "הארץ"] ∧
     (words.drop 58).take 10 = ["שכל", "נחלות", "שבעולם", "חיין", "יורשין", "מתים", "וכאן", "מתים", "יורשין", "חיין"]) ∧
    (initialShare true false true = true ∧ initialShare true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCohortsInTheLandDivision
