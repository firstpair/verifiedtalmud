import VerifiedTalmud.Catalog
/-! 48b:8. All who are examined are examined by women. The first flag is that a woman is examined; the second that the examiner is a woman. Rabbi Eliezer handed such cases to his wife and Rabbi Yishmael to his mother, so the examiner was a woman. They are taken to be the Tannaim Rabbi Eliezer ben Hyrcanus and Rabbi Yishmael ben Elisha. -/
namespace Talmud.WomenExamineWomen
open Catalog

def words : List String := ["ת\"ר", "כל", "הנבדקות", "נבדקות", "על", "פי", "נשים", "וכן", "היה", "רבי", "אליעזר", "מוסר", "לאשתו", "ורבי", "ישמעאל", "מוסר", "לאמו"]

abbrev properExaminer (womanExamined examinerWoman : Bool) := !womanExamined || examinerWoman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 6 = ["כל", "הנבדקות", "נבדקות", "על", "פי", "נשים"]) ∧
    (properExaminer true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 10 = ["וכן", "היה", "רבי", "אליעזר", "מוסר", "לאשתו", "ורבי", "ישמעאל", "מוסר", "לאמו"]) ∧
    (properExaminer w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WomenExamineWomen
