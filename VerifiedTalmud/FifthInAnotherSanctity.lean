import VerifiedTalmud.Catalog
/-! 10a:1–2. Asked. Unresolved. -/
namespace Talmud.FifthInAnotherSanctity
open Catalog

def paragraph1 : List String := ["או", "דילמא", "כל", "אותה", "קדושה", "אינו", "מוסיף", "חומש"]
def paragraph2 : List String := ["ואם", "תימצא", "לומר", "הדין", "גוף", "אחד", "כיון", "דבאותה", "קדושה", "קאים", "מוסיף", "חומש", "אלא", "נתכפר", "באחר", "וניתק", "זה", "לעולה", "מהו", "כי", "מוסיף", "חומש", "באותו", "הגוף", "באותה", "קדושה", "אבל", "בקדושה", "אחרת", "לא", "או", "דילמא", "כיון", "דאותו", "הגוף", "הוא", "מוסיף", "חומש", "תיקו"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved4005 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 8 = ["או", "דילמא", "כל", "אותה", "קדושה", "אינו", "מוסיף", "חומש"]) ∧
    (resolved4005 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 7 = ["כיון", "דאותו", "הגוף", "הוא", "מוסיף", "חומש", "תיקו"]) ∧
    (resolved4005 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifthInAnotherSanctity
