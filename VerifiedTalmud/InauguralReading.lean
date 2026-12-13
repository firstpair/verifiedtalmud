import VerifiedTalmud.Catalog
/-! 5b:6. TEXT Rabbi Yohanan in the name of Rabbi Shimon ben Yohai reads an indispensable spoken component in Moses’ address. -/
namespace Talmud.InauguralReading
open Catalog

def text : List String := ["א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחאי", "מניין", "שאף", "מקרא", "פרשה", "מעכב", "ת\"ל", "(ויקרא", "ח,", "ה)", "ויאמר", "משה", "אל", "העדה", "זה", "הדבר", "אשר", "צוה", "ה'", "אפילו", "דיבור", "מעכב"]

def linked (p q : Person) :=
  p = «rabbi-yochanan-b-napacha» ∧ q = «shimon-bar-yochai» ∧ text[20]? = some "הדבר" ∧ text[25]? = some "דיבור"

theorem terms : linked «rabbi-yochanan-b-napacha» «shimon-bar-yochai» ∧ text[16]? = some "משה" := by
  unfold linked; decide

def conforms (p : Person) (read other : Prop) := p = «moses» ∧ read ∧ other

theorem indispensable (read other : Prop) (ok : other) :
    ¬conforms «moses» read other ↔ ¬read := by
  simp [conforms,ok]

end Talmud.InauguralReading
