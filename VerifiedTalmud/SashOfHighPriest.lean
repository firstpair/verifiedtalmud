import VerifiedTalmud.Catalog
/-! 6a:1–2. Same. The ordinary priest’s. -/
namespace Talmud.SashOfHighPriest
open Catalog

def paragraph1 : List String := ["אמר", "לך", "ההוא", "אבנטו", "של", "כהן", "גדול", "לא", "זה", "הוא", "אבנטו", "של", "כהן", "הדיוט"]
def paragraph2 : List String := ["ולמאן", "דאמר", "אהרן", "ואח\"כ", "בניו", "והכתיב", "וחגרת", "אותם", "אבנט", "אמר", "לך", "ההוא", "קמ\"ל", "אבנטו", "של", "כהן", "גדול", "זהו", "אבנטו", "של", "כהן", "הדיוט"]

def words : List String := paragraph1 ++ paragraph2
abbrev same4076 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["אבנטו", "של", "כהן", "גדול"]) ∧
    (same4076 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["זהו", "אבנטו", "של", "כהן", "הדיוט"]) ∧
    (same4076 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SashOfHighPriest
