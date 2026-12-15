import VerifiedTalmud.Catalog
/-! 68b:1. The first flag marks an examination after the days of menstruation, the second that she found herself pure. In Levi’s baraita she is a possible zava whether she found herself pure or impure. The flags are as above. Levi teaches the same ruling for both results, so the outcome of an examination after the days does not change her status. Levi, who taught a baraita, is taken to be the Amora Levi ben Sisi. -/
namespace Talmud.LeviOnTheExaminationAfterTheDays
open Catalog

def words : List String := ["וכן", "תנא", "לוי", "במתניתא", "אחר", "הימים", "בין", "בדקה", "ומצאה", "טהורה", "בין", "בדקה", "ומצאה", "טמאה", "הרי", "זו", "ספק", "זבה"]

abbrev doubtfulZava (afterDays foundPure : Bool) : Bool := afterDays && (foundPure || !foundPure)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 3 = ["וכן", "תנא", "לוי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 6).take 12 = ["בין", "בדקה", "ומצאה", "טהורה", "בין", "בדקה", "ומצאה", "טמאה", "הרי", "זו", "ספק", "זבה"]) ∧
    (doubtfulZava true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 6 = ["וכן", "תנא", "לוי", "במתניתא", "אחר", "הימים"]) ∧
    (doubtfulZava true p = doubtfulZava true (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LeviOnTheExaminationAfterTheDays
