import VerifiedTalmud.Catalog
/-! 4b:2. Count festivals passed. Rabbi Meir names one, and Rabbi Eliezer ben Yaakov, whose identity among namesakes is not settled here, names two. A true flag means the festival of Sukkot has passed, whatever the count of festivals. -/
namespace Talmud.DelayAfterFestivals
open Catalog

def words : List String := ["ר'", "מאיר", "אומר", "כיון", "שעבר", "עליהן", "רגל", "אחד", "עובר", "בבל", "תאחר", "רבי", "אליעזר", "בן", "יעקב", "אומר", "כיון", "שעברו", "עליהן", "שני", "רגלים", "עובר", "בבל", "תאחר", "רבי", "אלעזר", "ברבי", "שמעון", "אומר", "כיון", "שעבר", "עליהן", "חג", "הסוכות", "עובר", "עליהן", "בבל", "תאחר"]

abbrev violatesByTabernacles (passed : Bool) := passed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 25).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (m e : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 3).take 5 = ["כיון", "שעבר", "עליהן", "רגל", "אחד"] ∧
     (words.drop 16).take 5 = ["כיון", "שעברו", "עליהן", "שני", "רגלים"]) ∧
    (m = 1 → e = 2 → m < e ∧ e - m = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 29).take 9 = ["כיון", "שעבר", "עליהן", "חג", "הסוכות", "עובר", "עליהן", "בבל", "תאחר"]) ∧
    (violatesByTabernacles s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DelayAfterFestivals
