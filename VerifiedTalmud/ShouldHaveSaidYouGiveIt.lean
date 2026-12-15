import VerifiedTalmud.Catalog
/-! 5a:21–22. The first flag marks that God said “who would give that they had such a heart”, the second that Israel answered “You give it”. They did not answer, so they missed the moment. The first flag marks that they received the manna, the second that they complained “our soul loathes”. Receiving a gift and complaining of it is ingratitude. -/
namespace Talmud.ShouldHaveSaidYouGiveIt
open Catalog

def paragraph21 : List String := ["תנו", "רבנן", "(דברים", "ה,", "כז)", "מי", "יתן", "והיה", "לבבם", "זה", "להם", "אמר", "להן", "משה", "לישראל", "כפויי", "טובה", "בני", "כפויי", "טובה", "בשעה", "שאמר", "הקדוש", "ברוך", "הוא", "לישראל", "מי", "יתן", "והיה", "לבבם", "זה", "להם", "היה", "להם", "לומר", "תן", "אתה"]
def paragraph22 : List String := ["כפויי", "טובה", "דכתיב", "(במדבר", "כא,", "ה)", "ונפשנו", "קצה"]

def words : List String := paragraph21 ++ paragraph22
abbrev missed (godAsked theyAnswered : Bool) : Bool := godAsked && !theyAnswered
abbrev ingrate (receivedGift complained : Bool) : Bool := receivedGift && complained

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 13).take 1 = ["משה"]) else
  false

theorem textualCase (g a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 32).take 5 = ["היה", "להם", "לומר", "תן", "אתה"]) ∧
    (missed g a = true ↔ g = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem consequence (r c : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 43).take 2 = ["ונפשנו", "קצה"]) ∧
    (ingrate r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.ShouldHaveSaidYouGiveIt
