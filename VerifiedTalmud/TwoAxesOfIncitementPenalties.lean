import VerifiedTalmud.Catalog
/-! 61b:5–7. The baraita cited by Abaye ranks consequences for body and property separately. True marks the harsher side on each axis. Keep individual liability on assent fixed as in Rav Yosef’s reading. Abaye objects that the baraita lists only the penalties as exceptions to uniform treatment. -/
namespace Talmud.TwoAxesOfIncitementPenalties
open Catalog

def paragraph5 : List String := ["יחיד", "מכלל", "רבים", "להחמיר", "על", "גופו", "ולהקל", "על", "ממונו"]
def paragraph6 : List String := ["רבים", "מכלל", "יחיד", "להקל", "על", "גופם", "ולהחמיר", "על", "ממונם"]
def paragraph7 : List String := ["בהא", "מילתא", "הוא", "דשאני", "אבל", "בכל", "מילי", "כי", "הדדי", "נינהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def context61bp4 : List String := ["איתיביה", "אביי", "מי", "שאני", "בין", "ניסת", "דרבים", "לניסת", "יחיד", "והתניא", "(דברים", "יג,", "ז)", "כי", "יסיתך", "אחיך", "בן", "אמך", "אחד", "יחיד", "הניסת", "ואחר", "רבים", "הניסתים", "והוציא", "הכתוב", "יחיד", "מכלל", "רבים", "ורבים", "מכלל", "יחיד"]
def context61bp3 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דכתיב", "(דברים", "יג,", "ט)", "לא", "תאבה", "לו", "ולא", "תשמע", "אליו", "הא", "אבה", "ושמע", "חייב"]
def context61bp2 : List String := ["ומתני'", "כאן", "ביחיד", "הניסת", "כאן", "ברבים", "הניסתים", "יחיד", "לא", "מימלך", "וטעי", "בתריה", "רבים", "מימלכי", "ולא", "טעו", "בתריה"]
def severity (group : Bool) := (!group, group)
def speechSuffices (uniform group : Bool) := uniform || !group
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context61bp4.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context61bp3.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (g h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 9 = ["יחיד", "מכלל", "רבים", "להחמיר", "על", "גופו", "ולהקל", "על", "ממונו"] ∧
     (words.drop 9).take 9 = ["רבים", "מכלל", "יחיד", "להקל", "על", "גופם", "ולהחמיר", "על", "ממונם"]) ∧
    ((severity g).1 ≠ (severity g).2 ∧ ((severity g).1 = (severity h).1 ↔ (severity g).2 = (severity h).2)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases h <;> decide

theorem consequence (group : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 10 = ["בהא", "מילתא", "הוא", "דשאני", "אבל", "בכל", "מילי", "כי", "הדדי", "נינהו"]) ∧
    (((context61bp2.drop 7).take 10 = ["יחיד", "לא", "מימלך", "וטעי", "בתריה", "רבים", "מימלכי", "ולא", "טעו", "בתריה"] ∧ (context61bp3.drop 16).take 4 = ["הא", "אבה", "ושמע", "חייב"]) ∧ (speechSuffices true group ≠ speechSuffices false group ↔ group = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases group <;> decide

end Talmud.TwoAxesOfIncitementPenalties
