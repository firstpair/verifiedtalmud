import VerifiedTalmud.Catalog
/-! 10b:3, 10b:4–5. In Rabbi Yoḥanan’s answer to Reish Lakish, assume the remarriage after ḥalitza blocks every other brother, ruling out the second co-wife step. A severe restriction alone then cannot get the case listed. With no continuation, the case fails both under Rabbi Yoḥanan’s classification as a negative prohibition and under the stricter premise. Only a case allowing continuation would expose the difference. -/
namespace Talmud.AnAnswerOnTheQuestionersPremise
open Catalog

def paragraph3 : List String := ["א\"ל", "לפי", "שאינה", "בצרת", "צרה"]
def paragraph4 : List String := ["ולימא", "ליה", "חייבי", "לאוין", "היא", "וחייבי", "לאוין", "בני", "חליצה", "ויבום", "נינהו"]
def paragraph5 : List String := ["לדבריו", "קאמר", "ליה", "לדידי", "חייבי", "לאוין", "הם", "וחייבי", "לאוין", "בני", "חליצה", "ויבום", "נינהו", "אלא", "לדידך", "חייבי", "כריתות", "נינהו", "לפי", "שאינן", "בצרת", "צרה"]
def context10bp2 : List String := ["ואע\"פ", "ששנו", "חכמים", "במשנתנו", "חמש", "עשרה", "יש", "לנו", "להוסיף", "שש", "עשרה", "כגון", "זו", "א\"ל", "ר\"ל", "לרבי", "יוחנן", "ללוי", "דאמר", "דאי", "נמי", "קתני", "לתני", "החולץ", "ליבמתו", "וחזר", "וקדשה", "ומת", "בלא", "בנים", "דמגו", "דאיהי", "אסורה", "צרתה", "נמי", "אסירא"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def listed (severe canContinue : Bool) := severe && canContinue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context10bp2.drop 14).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10bp2.drop 15).take 2 = ["לרבי", "יוחנן"]) else
  if p = «levi-b-sisi» then decide ((context10bp2.drop 17).take 1 = ["ללוי"]) else
  false

theorem noFurtherHouse (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (context10bp2.drop 23).take 4 = ["החולץ", "ליבמתו", "וחזר", "וקדשה"] ∧
     (words.drop 1).take 4 = ["לפי", "שאינה", "בצרת", "צרה"]) ∧
    (listed s false = false ∧ (listed s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem twoIndependentAnswers (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["ולימא", "ליה", "חייבי", "לאוין", "היא"] ∧
     (words.drop 29).take 5 = ["אלא", "לדידך", "חייבי", "כריתות", "נינהו"]) ∧
    (listed true c ≠ listed false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AnAnswerOnTheQuestionersPremise
