import VerifiedTalmud.Catalog
/-! 22a:5–6. Read Rabbi Akiva’s exchange with the Rabbis as seeking a speech act that imposes a personal restriction and incurs an offering for its breach. A prohibition applying to everyone lacks the first property, independently of the second. A konam can have personal scope. The answer attributes to Rabbi Akiva the absence of misuse liability in this case. Reversing just that premise makes the example pass both tests. -/
namespace Talmud.PersonalScopeAndAnOfferingForSpeech
open Catalog

def paragraph5 : List String := ["והרי", "הקדש", "אוסר", "לעצמו", "קאמרינן", "והאי", "אוסר", "על", "כל", "העולם", "כולו", "הוא"]
def paragraph6 : List String := ["הרי", "קונמות", "קסבר", "אין", "מעילה", "בקונמות"]

def words : List String := paragraph5 ++ paragraph6
def context21bp8 : List String := ["ת\"ש", "דאמרו", "לו", "לר\"ע", "היכן", "מצינו", "באוכל", "כל", "שהוא", "חייב", "שזה", "חייב", "ואם", "איתא", "לימא", "להו", "אנא", "בכל", "התורה", "כולה", "כר\"ש", "סבירא", "לי"]
def context22ap3 : List String := ["אמר", "להן", "היכן", "מצינו", "במדבר", "ומביא", "קרבן", "שזה", "מדבר", "ומביא", "קרבן:", "ולא", "והרי", "מגדף", "מדבר", "ואוסר", "קאמרינן", "והאי", "מדבר", "וחוטא", "הוא"]
def counterexample (personal offering : Bool) :=
  personal && offering
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context21bp8.drop 3).take 1 = ["לר\"ע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["והרי", "הקדש"] ∧
     (words.drop 5).take 7 = ["והאי", "אוסר", "על", "כל", "העולם", "כולו", "הוא"]) ∧
    (((context22ap3.drop 14).take 3 = ["מדבר", "ואוסר", "קאמרינן"]) ∧ (counterexample false c = false ∧ counterexample true c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 2 = ["הרי", "קונמות"] ∧
     (words.drop 15).take 3 = ["אין", "מעילה", "בקונמות"]) ∧
    (((context22ap3.drop 14).take 3 = ["מדבר", "ואוסר", "קאמרינן"]) ∧ (counterexample true c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PersonalScopeAndAnOfferingForSpeech
