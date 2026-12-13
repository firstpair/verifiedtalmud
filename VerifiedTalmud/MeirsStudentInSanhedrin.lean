import VerifiedTalmud.Catalog
import VerifiedTalmud.MeirOnTheHumanSubjectOfStudy
/-! 59a:4. The Sanhedrin quotation agrees for twenty-seven words with Rabbi Meir’s argument in Avodah Zarah. Within the comparison, widening the subject changes the result exactly for someone outside the listed groups who studies. Given the act of study, a change between the two readings identifies the outsider, independently of the opening abbreviations used for Rabbi Meir. -/
namespace Talmud.MeirsStudentInSanhedrin
open Catalog

def words : List String := ["מיתיבי", "היה", "ר\"מ", "אומר", "מניין", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "שהוא", "ככהן", "גדול", "שנאמר", "(ויקרא", "יח,", "ה)", "אשר", "יעשה", "אותם", "האדם", "וחי", "בהם", "כהנים", "לוים", "וישראלים", "לא", "נאמר", "אלא", "האדם", "הא", "למדת", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "הרי", "הוא", "ככהן", "גדול"]

open MeirOnTheHumanSubjectOfStudy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 7 = ["כהנים", "לוים", "וישראלים", "לא", "נאמר", "אלא", "האדם"]) ∧
    ((words.drop 14).take 27 = (MeirOnTheHumanSubjectOfStudy.words.drop 17).take 27 ∧ (broad i s ≠ narrow i s ↔ i = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(MeirOnTheHumanSubjectOfStudy.textualCase i s).2⟩

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 11 = ["הא", "למדת", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "הרי", "הוא", "ככהן", "גדול"]) ∧
    (broad i true ≠ narrow i true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  simpa using (MeirOnTheHumanSubjectOfStudy.textualCase i true).2

end Talmud.MeirsStudentInSanhedrin
