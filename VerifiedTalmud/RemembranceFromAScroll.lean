import VerifiedTalmud.Catalog
/-! 18a:12–13. The first flag says the reading is from a scroll, the second that it is aloud. Rava derives from “remembrance” in a book that it must be from a scroll. “Remember” means with the mouth, so both a scroll and an aloud reading are needed. -/
namespace Talmud.RemembranceFromAScroll
open Catalog

def paragraph12 : List String := ["קראה", "על", "פה", "לא", "יצא", "וכו':", "מנלן", "אמר", "רבא", "אתיא", "זכירה", "זכירה", "כתיב", "הכא", "והימים", "האלה", "נזכרים", "וכתיב", "התם", "(שמות", "יז,", "יד)", "כתב", "זאת", "זכרון", "בספר", "מה", "להלן", "בספר", "אף", "כאן", "בספר"]
def paragraph13 : List String := ["וממאי", "דהאי", "זכירה", "קריאה", "היא", "דלמא", "עיון", "בעלמא", "לא", "סלקא", "דעתך", "(דכתיב)", "(דברים", "כה,", "יז)", "זכור", "יכול", "בלב", "כשהוא", "אומר", "לא", "תשכח", "הרי", "שכחת", "הלב", "אמור", "הא", "מה", "אני", "מקיים", "זכור", "בפה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev fulfills (fromScroll aloud : Bool) : Bool := fromScroll && aloud

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["מה", "להלן", "בספר", "אף", "כאן", "בספר"]) ∧
    (fulfills false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 58).take 6 = ["הא", "מה", "אני", "מקיים", "זכור", "בפה:"]) ∧
    (fulfills a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RemembranceFromAScroll
