import VerifiedTalmud.Catalog
/-! 111b:7–8. The second interpretation repeats the entire sequence from the marriage example through the comparison to attachment to the Divine Presence. Read the three forms of association with scholars as independently sufficient examples. The list need not exhaust every possible form. -/
namespace Talmud.TheRepeatedExamplesOfAttachment
open Catalog

def paragraph7 : List String := ["אלא", "כל", "המשיא", "בתו", "לתלמיד", "חכם", "והעושה", "פרקמטיא", "לתלמידי", "חכמים", "והמהנה", "תלמידי", "חכמים", "מנכסיו", "מעלה", "עליו", "הכתוב", "כאילו", "מדבק", "בשכינה"]
def paragraph8 : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(דברים", "ל,", "כ)", "לאהבה", "את", "ה'", "אלהיך", "ולדבקה", "בו", "וכי", "אפשר", "לאדם", "לידבק", "בשכינה", "אלא", "כל", "המשיא", "בתו", "לתלמיד", "חכם", "והעושה", "פרקמטיא", "לתלמידי", "חכמים", "והמהנה", "תלמידי", "חכמים", "מנכסיו", "מעלה", "עליו", "הכתוב", "כאילו", "מדבק", "בשכינה"]

def words : List String := paragraph7 ++ paragraph8
abbrev attachment106 (marriage business resources : Bool) := marriage || business || resources

theorem textualCase  :
    ((words.drop 0).take 6 = ["אלא", "כל", "המשיא", "בתו", "לתלמיד", "חכם"] ∧
     (words.drop 17).take 3 = ["כאילו", "מדבק", "בשכינה"] ∧
     (words.drop 33).take 5 = ["וכי", "אפשר", "לאדם", "לידבק", "בשכינה"] ∧
     (words.drop 38).take 6 = ["אלא", "כל", "המשיא", "בתו", "לתלמיד", "חכם"]) ∧
    (paragraph8.drop (paragraph8.length - paragraph7.length) = paragraph7 ∧ paragraph7.length < paragraph8.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m b r : Bool) :
    ((words.drop 6).take 8 = ["והעושה", "פרקמטיא", "לתלמידי", "חכמים", "והמהנה", "תלמידי", "חכמים", "מנכסיו"] ∧
     (words.drop 14).take 6 = ["מעלה", "עליו", "הכתוב", "כאילו", "מדבק", "בשכינה"]) ∧
    (attachment106 m b r = false ↔ m = false ∧ b = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> cases r <;> decide

end Talmud.TheRepeatedExamplesOfAttachment
