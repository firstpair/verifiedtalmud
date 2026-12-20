import VerifiedTalmud.Catalog
/-! 17b:16, 17b:17. The objection tests an extension of the reasoning discussed for Rabbi Yehuda to testimony. Compare uninterrupted qualification with qualification at witnessing and at giving evidence. Contrast remaining a son-in-law with removal of the relationship before testimony. The continuation gives the same endpoint test for restored faculties. -/
namespace Talmud.WitnessFitnessAtTwoTimes
open Catalog

def paragraph16 : List String := ["אלא", "מעתה", "(ויקרא", "ה,", "א)", "והוא", "עד", "עד", "שיהא", "כשר", "מתחלתו", "ועד", "סופו"]
def paragraph17 : List String := ["וכי", "תימא", "הכי", "נמי", "והא", "תניא", "היה", "יודע", "לו", "בעדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו", "פקח", "ונתחרש", "פתוח", "ונסתמא", "שפוי", "ונשתטה", "הרי", "זה", "פסול", "אבל", "היה", "יודע", "לו", "עדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו"]
def context17bp14 : List String := ["ור'", "יהודה", "סבר", "דבר", "המכשיר", "ומאי", "ניהו", "אשם", "ר'", "אליעזר", "בן", "יעקב", "סבר", "הגורם", "לו", "טהרה", "ומאי", "ניהו", "ציפרים"]
def context18ap1 : List String := ["ואח\"כ", "מתה", "בתו", "פקח", "ונתחרש", "וחזר", "ונתפקח", "פתוח", "ונסתמא", "ואח\"כ", "נתפתח", "שפוי", "ונשתטה", "וחזר", "ונשתפה", "כשר", "זה", "הכלל", "כל", "שתחילתו", "וסופו", "בכשרות", "כשר"]
def words : List String := paragraph16 ++ paragraph17

def endpoints (saw _between testifies : Bool) := saw && testifies
def uninterrupted (saw between testifies : Bool) := saw && between && testifies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context17bp14.drop 1).take 4 = ["יהודה", "סבר", "דבר", "המכשיר"]) else
  false

theorem throughout (a b c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 8 = ["והוא", "עד", "עד", "שיהא", "כשר", "מתחלתו", "ועד", "סופו"]) ∧
    (uninterrupted a b c ≠ endpoints a b c ↔ a = true ∧ b = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem restored :
    ((context18ap1.drop 18).take 5 = ["כל", "שתחילתו", "וסופו", "בכשרות", "כשר"] ∧
     (words.drop 23).take 6 = ["עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו"] ∧
     (words.drop 35).take 8 = ["הרי", "זה", "פסול", "אבל", "היה", "יודע", "לו", "עדות"]) ∧
    (endpoints true false false = false ∧ endpoints true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessFitnessAtTwoTimes
