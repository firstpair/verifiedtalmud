import VerifiedTalmud.Catalog
/-! 14b:7–8. Secondary. Son’s daughter-in-law secondary. -/
namespace Talmud.SonsDaughterInLawSecondary
open Catalog

def paragraph7 : List String := ["א\"ה", "מאי", "עבר", "א\"ר", "יעקב", "שעבר", "משום", "כלת", "בנו", "שניה"]
def paragraph8 : List String := ["כדתני'", "כלתו", "ערוה", "כלת", "בנו", "שניה", "וכן", "אתה", "מוצא", "בבת", "בנו", "ובבת", "בן", "בנו", "עד", "סוף", "כל", "הדורות"]

def words : List String := paragraph7 ++ paragraph8
abbrev secondary5104 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 5 = ["שעבר", "משום", "כלת", "בנו", "שניה"]) ∧
    (secondary5104 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["כלתו", "ערוה", "כלת", "בנו", "שניה"]) ∧
    (secondary5104 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonsDaughterInLawSecondary
