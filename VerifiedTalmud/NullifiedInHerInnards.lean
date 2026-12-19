import VerifiedTalmud.Catalog
/-! 18a:1–2. Asked. At least. -/
namespace Talmud.NullifiedInHerInnards
open Catalog

def paragraph1 : List String := ["בטלו", "במעיה", "ואי", "סלקא", "דעתך", "מכלים", "הוא", "דהדר", "ביה", "אבל", "באוכלין", "כר'", "יוסי", "ור'", "שמעון", "סבירא", "ליה", "אמאי", "בטלו", "במעיה", "לגמרי"]
def paragraph2 : List String := ["נהי", "דטומאה", "חמורה", "לא", "מטמאו", "טומאה", "קלה", "מיהא", "ניטמאו"]

def words : List String := paragraph1 ++ paragraph2
abbrev lightImpurity4460 : Bool := true

theorem textualCase  :
    ((words.drop 17).take 4 = ["אמאי", "בטלו", "במעיה", "לגמרי"]) ∧
    (lightImpurity4460 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["טומאה", "קלה", "מיהא", "ניטמאו"]) ∧
    (lightImpurity4460 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NullifiedInHerInnards
