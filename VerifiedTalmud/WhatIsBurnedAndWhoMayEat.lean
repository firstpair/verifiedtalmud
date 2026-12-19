import VerifiedTalmud.Catalog
/-! 23a:1–6. Keep the listed procedural interruptions as one ground. For the remaining cases the mishna looks to the priestly husband. Distinguish the rules for the male priest’s own offering and access to most sacred portions from those for a priest’s daughter. Count uncovering and rending together as the opening pair, then two nazirite clauses, two concerning the daughter and three penalty clauses. Group the Hebrew predicates in order and check that none is repeated. -/
namespace Talmud.WhatIsBurnedAndWhoMayEat
open Catalog

def paragraph1 : List String := ["האומרת", "טמאה", "אני", "לך", "ושבאו", "לה", "עדים", "שהיא", "טמאה", "והאומרת", "איני", "שותה", "ושבעלה", "אינו", "רוצה", "להשקותה", "ושבעלה", "בא", "עליה", "בדרך"]
def paragraph2 : List String := ["וכל", "הנשואות", "לכהנים", "מנחותיהן", "נשרפות", "בת", "ישראל", "שנשאת", "לכהן", "מנחתה", "נשרפת", "וכהנת", "שנשאת", "לישראל", "מנחתה", "נאכלת"]
def paragraph3 : List String := ["מה", "בין", "כהן", "לכהנת", "מנחת", "כהנת", "נאכלת", "ומנחת", "כהן", "אינה", "נאכלת", "כהנת", "מתחללת", "וכהן", "אין", "מתחלל"]
def paragraph4 : List String := ["כהנת", "מטמאה", "למתים", "ואין", "כהן", "מטמא", "למתים", "כהן", "אוכל", "בקדשי", "קדשים", "ואין", "כהנת", "אוכלת", "בקדשי", "קדשים"]
def paragraph5 : List String := ["מה", "בין", "איש", "לאשה", "האיש", "פורע", "ופורם", "ואין", "האשה", "פורעת", "ופורמת", "האיש", "מדיר", "את", "בנו", "בנזיר", "ואין", "האשה", "מדרת", "בנה", "בנזיר", "האיש", "מגלח", "על", "נזירות", "אביו", "ואין", "האשה", "מגלחת", "על", "נזירות", "אביה"]
def paragraph6 : List String := ["האיש", "מקדש", "את", "בתו", "ואין", "האשה", "מקדשת", "את", "בתה", "האיש", "מוכר", "את", "בתו", "ואין", "האשה", "מוכרת", "את", "בתה", "האיש", "נסקל", "ערום", "ואין", "האשה", "נסקלת", "ערומה", "האיש", "נתלה", "ואין", "האשה", "נתלית", "האיש", "נמכר", "בגניבתו", "ואין", "האשה", "נמכרת", "בגניבתה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def context22bp8 : List String := ["נטמאת", "מנחתה", "עד", "שלא", "קדשה", "בכלי", "הרי", "היא", "ככל", "המנחות", "ותפדה", "ואם", "משקדשה", "בכלי", "הרי", "היא", "ככל", "המנחות", "ותשרף", "ואלו", "שמנחותיהן", "נשרפות"]
def burned (interrupted husbandPriest _daughterPriest : Bool) :=
  interrupted || husbandPriest
def contrasts : List (List String) := [
  ["פורע ופורם"], ["מדיר", "מגלח"], ["מקדש", "מוכר"],
  ["נסקל", "נתלה", "נמכר"]]

theorem textualCase (h d : Bool) :
    ((words.drop 0).take 4 = ["האומרת", "טמאה", "אני", "לך"] ∧
     (words.drop 16).take 4 = ["ושבעלה", "בא", "עליה", "בדרך"] ∧
     (words.drop 25).take 4 = ["בת", "ישראל", "שנשאת", "לכהן"] ∧
     (words.drop 40).take 3 = ["מנחת", "כהנת", "נאכלת"] ∧
     (words.drop 59).take 4 = ["כהן", "אוכל", "בקדשי", "קדשים"]) ∧
    (((context22bp8.drop 19).take 3 = ["ואלו", "שמנחותיהן", "נשרפות"]) ∧ (burned false h d = h ∧ burned true h d = true ∧ burned false false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence  :
    ((words.drop 72).take 3 = ["האיש", "פורע", "ופורם"] ∧
     (words.drop 79).take 5 = ["האיש", "מדיר", "את", "בנו", "בנזיר"] ∧
     (words.drop 89).take 5 = ["האיש", "מגלח", "על", "נזירות", "אביו"] ∧
     (words.drop 100).take 4 = ["האיש", "מקדש", "את", "בתו"] ∧
     (words.drop 109).take 4 = ["האיש", "מוכר", "את", "בתו"] ∧
     (words.drop 118).take 3 = ["האיש", "נסקל", "ערום"] ∧
     (words.drop 125).take 2 = ["האיש", "נתלה"] ∧
     (words.drop 130).take 3 = ["האיש", "נמכר", "בגניבתו"]) ∧
    (contrasts.map List.length = [1, 2, 2, 3] ∧ contrasts.flatten.length = 8 ∧ contrasts.flatten.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsBurnedAndWhoMayEat
