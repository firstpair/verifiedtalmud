import VerifiedTalmud.Catalog
/-! 60b:1, 60b:2, 60b:3, 60b:4. Use the conditional approach associated with Rabbi Shimon above. Compare the two endpoints named here, unimpeded purity and both conditions present. The coordinates represent the first and final burnt offerings. Take the first time for sacred food and the second for wine and contact with the dead. Compare day eight in each case and the shift from forty-four to sixty-seven. Compare the two mixed cases coordinate by coordinate. The first permission shifts by twenty-nine days and the second by seven. Order the three schedules componentwise. The first date can tie while the second date is strictly earliest in the both-certain case. -/
namespace Talmud.WaitingWithTwoUncertainStatuses
open Catalog

def paragraph1 : List String := ["ואי", "ודאי", "נזיר", "הוא", "עולה", "הראשונה", "חובה", "וזו", "נדבה", "ואם", "טמא", "ומוחלט", "הוא", "עולה", "הראשונה", "נדבה", "וזו", "חובה", "וזה", "שאר", "קרבנו"]
def paragraph2 : List String := ["טמא", "ספק", "ומוחלט", "ודאי", "אוכל", "בקדשים", "לאחר", "שמונה", "ימים", "ושותה", "יין", "ומיטמא", "למתים", "לאחר", "ששים", "ושבעה", "ימים"]
def paragraph3 : List String := ["מוחלט", "ספק", "וטמא", "ודאי", "אוכל", "בקדשים", "לאחר", "שלשים", "ושבעה", "ימים", "ושותה", "יין", "ומיטמא", "למתים", "לאחר", "שבעים", "וארבעה", "ימים"]
def paragraph4 : List String := ["טמא", "ודאי", "ומוחלט", "ודאי", "אוכל", "בקדשים", "לאחר", "שמונה", "ימים", "ושותה", "יין", "ומיטמא", "למתים", "לאחר", "ארבעים", "וארבעה", "ימים"]
def context60ap8 : List String := ["ואי", "לאו", "מצורע", "הוא", "ולאו", "טמא", "הוא", "ציפורין", "אבראי", "קא", "מתעבדין", "חטאת", "העוף", "לקבורה", "עולת", "בהמה", "הויא", "חובתו", "והא", "בעי", "אשם", "רבי", "שמעון", "היא", "דאמר", "מייתי", "ומתני"]
def context60ap10 : List String := ["וחדא", "לספק", "טומאתו", "תגלחת", "רביעית", "מביא", "קרבן", "טהרה", "ומתני"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4

inductive CaseKind where
  | uncertainImpurity | uncertainAffliction | bothCertain
  deriving DecidableEq
def times : CaseKind → Nat × Nat
  | .uncertainImpurity => (8,67)
  | .uncertainAffliction => (37,74)
  | .bothCertain => (8,44)
def obligatory (pure : Bool) := (pure,!pure)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context60ap8.drop 21).take 6 = ["רבי", "שמעון", "היא", "דאמר", "מייתי", "ומתני"]) else
  false

theorem pair (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context60ap10.drop 3).take 6 = ["תגלחת", "רביעית", "מביא", "קרבן", "טהרה", "ומתני"] ∧
     (words.drop 4).take 5 = ["עולה", "הראשונה", "חובה", "וזו", "נדבה"] ∧
     (words.drop 13).take 5 = ["עולה", "הראשונה", "נדבה", "וזו", "חובה"]) ∧
    ((obligatory p).1 ≠ (obligatory p).2 ∧ ((obligatory p).1 || (obligatory p).2) = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem confirmed :
    ((words.drop 21).take 4 = ["טמא", "ספק", "ומוחלט", "ודאי"] ∧
     (words.drop 34).take 4 = ["לאחר", "ששים", "ושבעה", "ימים"]) ∧
    ((times .uncertainImpurity).1 = (times .bothCertain).1 ∧ (times .uncertainImpurity).2 - (times .bothCertain).2 = 23) := by
  refine ⟨by decide, ?_⟩
  decide

theorem opposite :
    ((words.drop 38).take 4 = ["מוחלט", "ספק", "וטמא", "ודאי"] ∧
     (words.drop 52).take 4 = ["לאחר", "שבעים", "וארבעה", "ימים"]) ∧
    ((times .uncertainAffliction).1 - (times .uncertainImpurity).1 = 29 ∧ (times .uncertainAffliction).2 - (times .uncertainImpurity).2 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem bothCertain (c : CaseKind) :
    ((words.drop 56).take 4 = ["טמא", "ודאי", "ומוחלט", "ודאי"] ∧
     (words.drop 69).take 4 = ["לאחר", "ארבעים", "וארבעה", "ימים"]) ∧
    ((times .bothCertain).1 ≤ (times c).1 ∧ ((times .bothCertain).2 < (times c).2 ↔ c ≠ .bothCertain)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WaitingWithTwoUncertainStatuses
