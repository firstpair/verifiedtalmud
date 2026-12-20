import VerifiedTalmud.Catalog
/-! 10a:21. In the discussion of Rabbi Shimon’s assignments, distinguish repeating the yearly expiation from using one offering for another task as well. Each restriction alone misses exactly the case addressed only by the other. Read the continuation in Numbers as supplying the comparison. Fix observance by the inner goat and compare an unrestricted outer goat with one subject to both limits. -/
namespace Talmud.TwoLimitsFromOneWord
open Catalog

def words : List String := ["והא", "כי", "כתיב", "אחת", "בשעיר", "הנעשה", "בפנים", "הוא", "דכתיב", "אמר", "קרא", "(במדבר", "כט,", "יא)", "מלבד"]
def context10ap18 : List String := ["היה", "ר'", "שמעון", "אומר", "שעירי", "ראשי", "חדשים", "מכפרין", "על", "טהור", "שאכל", "את", "הטמא", "כו':"]
def context10ap20 : List String := ["בשלמא", "דרגלים", "לא", "מכפרין", "אדיום", "הכפורים", "דאמר", "קרא", "אחת", "בשנה", "כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה", "אלא", "דיום", "הכפורים", "ניכפרו", "אדרגלים", "אמר", "קרא", "אחת", "כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"]
def context10bp1 : List String := ["חטאת", "הכפורים", "ואיתקוש", "חיצון", "לפנימי:"]


def acceptable (annualExtra differentTask : Bool) := !annualExtra && !differentTask

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context10ap18.drop 0).take 4 = ["היה", "ר'", "שמעון", "אומר"]) else
  false

theorem twoDirections (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context10ap20.drop 10).take 7 = ["כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה"] ∧
     (context10ap20.drop 25).take 7 = ["כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"] ∧
     (words.drop 0).take 9 = ["והא", "כי", "כתיב", "אחת", "בשעיר", "הנעשה", "בפנים", "הוא", "דכתיב"]) ∧
    ((acceptable a b ≠ !a ↔ a = false ∧ b = true) ∧ (acceptable a b ≠ !b ↔ a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem externalByComparison (a b : Bool) :
    ((context10bp1.drop 0).take 5 = ["חטאת", "הכפורים", "ואיתקוש", "חיצון", "לפנימי:"] ∧
     (words.drop 9).take 6 = ["אמר", "קרא", "(במדבר", "כט,", "יא)", "מלבד"]) ∧
    ((true && acceptable a b) ≠ true ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoLimitsFromOneWord
