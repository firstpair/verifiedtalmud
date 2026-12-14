import VerifiedTalmud.Catalog
/-! 2b:3–4. A true flag means Rabbi Eliezer derives the rule from the lulav. The other source is the water libation. The lulav is taken by day and the libation may begin from the evening. Two derivations agree exactly when they use the same source. -/
namespace Talmud.MentionSourceDayOrEvening
open Catalog

def paragraph3 : List String := ["ר'", "אליעזר", "אומר", "מיום", "טוב", "הראשון", "של", "חג", "כו':", "איבעיא", "להו", "ר'", "אליעזר", "מהיכא", "גמיר", "לה", "מלולב", "גמר", "לה", "או", "מניסוך", "המים", "גמר", "לה"]
def paragraph4 : List String := ["מלולב", "גמר", "לה", "מה", "לולב", "ביום", "אף", "הזכרה", "ביום", "או", "דלמא", "מניסוך", "המים", "גמר", "לה", "מה", "ניסוך", "המים", "מאורתא", "דאמר", "מר", "(במדבר", "כט,", "יח)", "ומנחתם", "ונסכיהם", "אפילו", "בלילה", "אף", "הזכרה", "מאורתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev byDay (fromLulav : Bool) := fromLulav

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 2 = ["אליעזר", "מהיכא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 8 = ["מלולב", "גמר", "לה", "או", "מניסוך", "המים", "גמר", "לה"]) ∧
    (byDay l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 6 = ["מה", "לולב", "ביום", "אף", "הזכרה", "ביום"] ∧
     (words.drop 39).take 4 = ["מה", "ניסוך", "המים", "מאורתא"]) ∧
    (byDay a ≠ byDay b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MentionSourceDayOrEvening
