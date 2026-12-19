import VerifiedTalmud.Catalog
/-! 5a:15–17. Take fitness without credit under the changed intent as the proposed common rule. Among total burning, waving the breast and thigh, communal availability and accompaniment by bread, only one objection survives combining burnt and peace offerings. Thanksgiving defeats communal availability as a necessary condition. Its own requirement of bread cannot serve as a shared distinction either. This checks the four candidate objections only. -/
namespace Talmud.TestingTheCommonElementWithThanksgiving
open Catalog

def paragraph15 : List String := ["עולה", "תוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "קדשים", "ושחטן", "שלא", "לשמן", "כשירין", "ואין", "מרצין", "אף", "אני", "אביא", "אשם", "שהוא", "קודש", "ושחטו", "שלא", "לשמו", "כשר", "ואינו", "מרצה"]
def paragraph16 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "ישנו", "בציבור"]
def paragraph17 : List String := ["תודה", "תוכיח"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
def context5ap12 : List String := ["מה", "לעולה", "שכן", "כליל"]
def context5ap13 : List String := ["שלמים", "יוכיחו"]
def context5ap14 : List String := ["מה", "לשלמים", "שכן", "טעונין", "נסכין", "ותנופת", "חזה", "ושוק"]
def context5bp1 : List String := ["מה", "לתודה", "שכן", "טעונה", "לחם"]
inductive Feature where
  | entire | waved | communal | bread
  deriving DecidableEq
def burnt (f : Feature) := f == .entire || f == .communal
def peace (f : Feature) := f == .waved || f == .communal
def thanks (f : Feature) := f == .waved || f == .bread

theorem textualCase (f : Feature) :
    ((words.drop 0).take 4 = ["עולה", "תוכיח", "וחזר", "הדין"] ∧
     (words.drop 17).take 8 = ["שהן", "קדשים", "ושחטן", "שלא", "לשמן", "כשירין", "ואין", "מרצין"] ∧
     (words.drop 25).take 4 = ["אף", "אני", "אביא", "אשם"] ∧
     (words.drop 37).take 7 = ["מה", "להצד", "השוה", "שבהן", "שכן", "ישנו", "בציבור"]) ∧
    (((context5ap12.drop 0).take 4 = ["מה", "לעולה", "שכן", "כליל"] ∧ (context5ap13.drop 0).take 2 = ["שלמים", "יוכיחו"] ∧ (context5ap14.drop 0).take 8 = ["מה", "לשלמים", "שכן", "טעונין", "נסכין", "ותנופת", "חזה", "ושוק"]) ∧ ((burnt f = true ∧ peace f = true) ↔ f = .communal)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Feature) :
    ((words.drop 44).take 2 = ["תודה", "תוכיח"]) ∧
    (((context5bp1.drop 0).take 5 = ["מה", "לתודה", "שכן", "טעונה", "לחם"]) ∧ (¬ (burnt f = true ∧ peace f = true ∧ thanks f = true) ∧ thanks .bread = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TestingTheCommonElementWithThanksgiving
