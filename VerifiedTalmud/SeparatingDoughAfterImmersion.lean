import VerifiedTalmud.Catalog
/-! 71b:12–16. The common ground allows the immersed woman second tithe. Dough awaiting separation remains ordinary for this purpose. Put the portion alongside before designation. The second flag tests handling as ordinary dough and the last tests adjacency. For the stated loaf contact distinguish liquid treated like that touched by one awaiting sunset from the cited primary source. The exceptional status matters only with contact in this comparison. -/
namespace Talmud.SeparatingDoughAfterImmersion
open Catalog

def paragraph12 : List String := ["גמ׳", "דאמר", "מר", "טבל", "ועלה", "אוכל", "במעשר"]
def paragraph13 : List String := ["וקוצה", "לה", "חלה", "חולין", "הטבולין", "לחלה", "לאו", "כחלה", "דמו"]
def paragraph14 : List String := ["ומקפת", "דאמר", "מר", "מצוה", "לתרום", "מן", "המוקף"]
def paragraph15 : List String := ["וקורא", "לה", "שם", "סד\"א", "נגזור", "דלמא", "אתי", "למנגע", "בה", "מאבראי", "קמ\"ל"]
def paragraph16 : List String := ["ואם", "נפל", "מרוקה", "דתנן", "משקה", "טבול", "יום", "(משקין", "היוצאין", "ממנו)", "כמשקין", "הנוגע", "בהם", "ואלו", "ואלו", "אינן", "מטמאין", "חוץ", "ממשקה", "הזב", "שהוא", "אב", "הטומאה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context71bp9 : List String := ["מתני׳", "ומודים", "שהיא", "אוכלת", "במעשר", "וקוצה", "לה", "חלה", "ומקפת", "וקורא", "לה", "שם"]
def context71bp10 : List String := ["ואם", "נפל", "מרוקה", "ומדם", "טהרה", "על", "ככר", "של", "תרומה", "שהוא", "טהור"]
def procedure (immersed adjacent named : Bool) :=
  (immersed, immersed && !named, adjacent)
def fluid (source touches : Bool) := source && touches

theorem textualCase (n : Bool) :
    ((words.drop 3).take 4 = ["טבל", "ועלה", "אוכל", "במעשר"] ∧
     (words.drop 10).take 6 = ["חולין", "הטבולין", "לחלה", "לאו", "כחלה", "דמו"] ∧
     (words.drop 19).take 4 = ["מצוה", "לתרום", "מן", "המוקף"] ∧
     (words.drop 27).take 6 = ["נגזור", "דלמא", "אתי", "למנגע", "בה", "מאבראי"]) ∧
    (((context71bp9.drop 1).take 11 = ["ומודים", "שהיא", "אוכלת", "במעשר", "וקוצה", "לה", "חלה", "ומקפת", "וקורא", "לה", "שם"]) ∧ (procedure true true n = (true, !n, true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    ((words.drop 44).take 3 = ["כמשקין", "הנוגע", "בהם"] ∧
     (words.drop 51).take 6 = ["חוץ", "ממשקה", "הזב", "שהוא", "אב", "הטומאה"]) ∧
    (((context71bp10.drop 0).take 11 = ["ואם", "נפל", "מרוקה", "ומדם", "טהרה", "על", "ככר", "של", "תרומה", "שהוא", "טהור"]) ∧ (fluid true t ≠ fluid false t ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SeparatingDoughAfterImmersion
