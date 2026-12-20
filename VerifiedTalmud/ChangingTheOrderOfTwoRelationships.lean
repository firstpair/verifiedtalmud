import VerifiedTalmud.Catalog
/-! 40b:32. Start from the woman released by ḥalitza and apply the relations in order. Among the two mixed paths only taking the co-wife of her relative produces this restriction. In the reply on the next side the relative typically accompanies the woman to court. Treat typical attendance as the distinguishing feature of the two mixed paths. -/
namespace Talmud.ChangingTheOrderOfTwoRelationships
open Catalog

def words : List String := ["מאי", "שנא", "האי", "ומאי", "שנא", "האי"]
def context40bp3 : List String := ["מותר", "אדם", "בקרובת", "צרת", "חלוצתו", "ואסור", "בצרת", "קרובת", "חלוצתו:"]
def context41ap1 : List String := ["הך", "דאזלא", "בהדה", "לבי", "דינא", "גזרו", "בהו", "רבנן", "האי", "דלא", "אזלא", "בהדה", "לבי", "דינא", "לא", "גזרו", "בהו", "רבנן:"]


inductive Step where
  | relative | coWife
  deriving DecidableEq
def bar (first second : Step) := decide (first = .relative ∧ second = .coWife)
def accompanies (first : Step) := decide (first = .relative)

theorem twoOrders (a b : Step) :
    ((context40bp3.drop 0).take 5 = ["מותר", "אדם", "בקרובת", "צרת", "חלוצתו"] ∧
     (context40bp3.drop 5).take 4 = ["ואסור", "בצרת", "קרובת", "חלוצתו:"] ∧
     (words.drop 0).take 3 = ["מאי", "שנא", "האי"]) ∧
    (a ≠ b → bar a b ≠ bar b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem visibleAtCourt (a b : Step) :
    ((context40bp3.drop 0).take 5 = ["מותר", "אדם", "בקרובת", "צרת", "חלוצתו"] ∧
     (context40bp3.drop 5).take 4 = ["ואסור", "בצרת", "קרובת", "חלוצתו:"] ∧
     (context41ap1.drop 0).take 8 = ["הך", "דאזלא", "בהדה", "לבי", "דינא", "גזרו", "בהו", "רבנן"] ∧
     (words.drop 3).take 3 = ["ומאי", "שנא", "האי"]) ∧
    (a ≠ b → bar a b = accompanies a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ChangingTheOrderOfTwoRelationships
