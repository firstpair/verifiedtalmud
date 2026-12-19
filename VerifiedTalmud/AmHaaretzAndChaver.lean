import VerifiedTalmud.Catalog
/-! 32a:14–15. The flag says whether a chaver. Need not tithe. -/
namespace Talmud.AmHaaretzAndChaver
open Catalog

def paragraph14 : List String := ["אמר", "מר", "במה", "דברים", "אמורים", "בעם", "הארץ", "אבל", "בחבר", "אוכל", "ואינו", "צריך", "לעשר", "דברי", "רבי"]
def paragraph15 : List String := ["האי", "עם", "הארץ", "דקאמר", "ליה", "למאן", "אילימא", "דקאמר", "לעם", "הארץ", "חבריה", "מעשרן", "דמאי", "מי", "ציית", "אלא", "בעם", "הארץ", "דקאמר", "ליה", "לחבר", "אימא", "סיפא", "נראין", "דברי", "מדברי", "אבא", "מוטב", "שיחשדו", "חברים", "לתרום", "שלא", "מן", "המוקף", "ואל", "יאכילו", "לעמי", "הארץ", "טבלין", "עמי", "הארץ", "מאי", "בעי", "התם"]

def words : List String := paragraph14 ++ paragraph15
abbrev tithes4050 (chaver : Bool) : Bool := !chaver

theorem textualCase  :
    ((words.drop 2).take 5 = ["במה", "דברים", "אמורים", "בעם", "הארץ"]) ∧
    (tithes4050 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["אבל", "בחבר", "אוכל", "ואינו", "צריך", "לעשר"]) ∧
    (tithes4050 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmHaaretzAndChaver
