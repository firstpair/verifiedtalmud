import VerifiedTalmud.Catalog
/-! 3a:2. Rabbi Meir contrasts a list of Israelite groups with a general term. In this comparison, the broader wording adds precisely a student outside the listed groups. Within Rabbi Meir’s argument the comparison includes both the outsider and the insider who study. Removing the act of study removes the premise for both. -/
namespace Talmud.MeirOnTheHumanSubjectOfStudy
open Catalog

def words : List String := ["ולא", "והתניא", "היה", "רבי", "מאיר", "אומר", "מנין", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "שהוא", "ככהן", "גדול", "תלמוד", "לומר", "(ויקרא", "יח,", "ה)", "אשר", "יעשה", "אותם", "האדם", "וחי", "בהם", "כהנים", "לוים", "וישראלים", "לא", "נאמר", "אלא", "האדם", "הא", "למדת", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "הרי", "הוא", "ככהן", "גדול"]

def narrow (insider studies : Bool) := insider && studies
def broad (_insider studies : Bool) := studies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 7 = ["כהנים", "לוים", "וישראלים", "לא", "נאמר", "אלא", "האדם"] ∧
     (words.drop 35).take 9 = ["שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "הרי", "הוא", "ככהן", "גדול"]) ∧
    (broad i s ≠ narrow i s ↔ i = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 9 = ["מנין", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "שהוא", "ככהן", "גדול"] ∧
     (words.drop 20).take 6 = ["אשר", "יעשה", "אותם", "האדם", "וחי", "בהם"]) ∧
    ((broad true s = true ∧ broad false s = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MeirOnTheHumanSubjectOfStudy
