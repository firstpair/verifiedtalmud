import VerifiedTalmud.Catalog
/-! 50b:9–12. The model gives the earlier act in the comparison case. A writ is compared to release, and betrothal to a prior union. Separate the continuing requirement from the question whether a new act takes effect after release. Both prior betrothal and prior union still require a writ. -/
namespace Talmud.TwoAftereffectsOfDefectiveActs
open Catalog

def paragraph9 : List String := ["ומ\"ט", "אמור", "רבנן", "ביאה", "פסולה", "יש", "אחריה", "כלום"]
def paragraph10 : List String := ["אמרי", "אי", "ביאה", "אחר", "הגט", "היא", "גזירה", "ביאה", "אחר", "הגט", "משום", "ביאה", "אחר", "חליצה", "ואי", "ביאה", "אחר", "מאמר", "היא", "גזירה", "ביאה", "אחר", "מאמר", "משום", "ביאה", "אחר", "ביאה"]
def paragraph11 : List String := ["ומ\"ט", "אמור", "רבנן", "האי", "חליצה", "פסולה", "אין", "אחריה", "כלום", "אמרי", "מאי", "לגזור", "נגזור", "חליצה", "אחר", "הגט", "משום", "חליצה", "אחר", "חליצה", "כל", "כי", "הני", "תחלוץ", "ותיזיל"]
def paragraph12 : List String := ["ליגזור", "חליצה", "אחר", "מאמר", "משום", "חליצה", "אחר", "ביאה", "אטו", "חליצה", "אחר", "מאמר", "מי", "לא", "בעיא", "גט", "למאמרו", "חליצה", "אחר", "ביאה", "נמי", "בעיא", "גט", "לביאתו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
inductive Prior where | writ | betrothal | union deriving DecidableEq
open Prior
abbrev comparison (p : Prior) := if p = writ then "חליצה" else "ביאה"
abbrev needsWrit (p : Prior) := p ≠ writ

theorem textualCase  :
    ((words.drop 15).take 7 = ["ביאה", "אחר", "הגט", "משום", "ביאה", "אחר", "חליצה"] ∧
     (words.drop 28).take 7 = ["ביאה", "אחר", "מאמר", "משום", "ביאה", "אחר", "ביאה"]) ∧
    (comparison writ = "חליצה" ∧ comparison betrothal = "ביאה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 5 = ["חליצה", "פסולה", "אין", "אחריה", "כלום"] ∧
     (words.drop 72).take 12 = ["מי", "לא", "בעיא", "גט", "למאמרו", "חליצה", "אחר", "ביאה", "נמי", "בעיא", "גט", "לביאתו"]) ∧
    (needsWrit betrothal ∧ needsWrit union ∧ (needsWrit betrothal ↔ needsWrit union)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAftereffectsOfDefectiveActs
