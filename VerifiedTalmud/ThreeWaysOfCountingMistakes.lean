import VerifiedTalmud.Catalog
/-! 67b:17. Assume one continuous lapse about the principle versus specific lapses about the days. At least one qualifying act occurs each day. Assume the day is known and errors are about the labors, with no intervening corrections. All acts under one primary category contribute once. -/
namespace Talmud.ThreeWaysOfCountingMistakes
open Catalog

def words : List String := ["מתני׳", "כלל", "גדול", "אמרו", "בשבת", "כל", "השוכח", "עיקר", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "אינו", "חייב", "אלא", "חטאת", "אחת", "היודע", "עיקר", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "חייב", "על", "כל", "שבת", "ושבת", "היודע", "שהוא", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "חייב", "על", "כל"]
def context68ap1 : List String := ["אב", "מלאכה", "ומלאכה", "העושה", "מלאכות", "הרבה", "מעין", "מלאכה", "אחת", "אינו", "חייב", "אלא", "חטאת", "אחת:"]


def offerings (knowsRule knowsDay : Bool) (days kinds : Nat) :=
  if !knowsRule then 1 else if knowsDay then kinds else days

theorem oneOrManyDays (d k : Nat) :
    ((words.drop 5).take 4 = ["כל", "השוכח", "עיקר", "שבת"] ∧
     (words.drop 14).take 5 = ["אינו", "חייב", "אלא", "חטאת", "אחת"] ∧
     (words.drop 27).take 5 = ["חייב", "על", "כל", "שבת", "ושבת"]) ∧
    (0 < d → offerings true false d k - offerings false false d k = d-1 ∧ (offerings true false d k = offerings false false d k ↔ d=1)) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

theorem groupByKind (d extra k : Nat) :
    ((context68ap1.drop 0).take 3 = ["אב", "מלאכה", "ומלאכה"] ∧
     (context68ap1.drop 3).take 11 = ["העושה", "מלאכות", "הרבה", "מעין", "מלאכה", "אחת", "אינו", "חייב", "אלא", "חטאת", "אחת:"] ∧
     (words.drop 32).take 11 = ["היודע", "שהוא", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "חייב", "על", "כל"]) ∧
    (offerings true true (d+extra) k = offerings true true d k ∧ offerings true true d 1 = 1 ∧ (offerings true true d k = offerings true false d k ↔ k = d)) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

end Talmud.ThreeWaysOfCountingMistakes
