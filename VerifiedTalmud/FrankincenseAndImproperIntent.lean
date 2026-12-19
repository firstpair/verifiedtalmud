import VerifiedTalmud.Catalog
/-! 59b:15. Hold other conditions fixed. In Rav Naḥman bar Yitzḥak’s baraita wrong place alone invalidates before and after gathering the frankincense. Of the four cases only the improper time intention after removal produces the category associated with karet for eating. -/
namespace Talmud.FrankincenseAndImproperIntent
open Catalog

def words : List String := ["ואם", "משליקט", "לבונתה", "מחשב", "עליה", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]

def context59bp14 : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "נחמן", "בר", "יצחק", "תניא", "מנחת", "חוטא", "ומנחת", "קנאות", "שנתן", "עליה", "לבונה", "מלקט", "את", "הלבונה", "וכשרה", "ואם", "עד", "שלא", "ליקט", "לבונתה", "חישב", "עליה", "בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]
inductive Outcome where
  | invalid | piggul
  deriving DecidableEq
def effect (removed outOfTime : Bool) :=
  if removed && outOfTime then Outcome.piggul else Outcome.invalid
def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((context59bp14.drop 3).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (removed : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 3 = ["ואם", "משליקט", "לבונתה"] ∧
     (words.drop 5).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]) ∧
    (((context59bp14.drop 21).take 16 = ["עד", "שלא", "ליקט", "לבונתה", "חישב", "עליה", "בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]) ∧ (effect removed false = .invalid)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases removed <;> decide

theorem consequence (removed time : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 11).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]) ∧
    (((context59bp14.drop 21).take 16 = ["עד", "שלא", "ליקט", "לבונתה", "חישב", "עליה", "בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]) ∧ (effect removed time = .piggul ↔ removed = true ∧ time = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases removed <;> cases time <;> decide

end Talmud.FrankincenseAndImproperIntent
