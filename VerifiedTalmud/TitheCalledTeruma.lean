import VerifiedTalmud.Catalog
/-! 59a:1. Estimate. Teruma. -/
namespace Talmud.TitheCalledTeruma
open Catalog

def words : List String := ["אף", "תרומת", "מעשר", "נטלת", "באומד", "ובמחשבה", "ומעשר", "קרייה", "רחמנא", "תרומה", "דכתיב", "(במדבר", "יח,", "כד)", "כי", "את", "מעשר", "בני", "ישראל", "אשר", "ירימו", "לה'", "תרומה", "נתתי", "ללוים", "לנחלה", "ואיתקש", "מעשר", "בהמה", "למעשר", "דגן", "מה", "מעשר", "דגן", "ניטל", "באומד", "ובמחשבה", "אף", "מעשר", "בהמה", "ניטל", "באומד", "ובמחשבה"]

abbrev estimate5603 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אף", "תרומת", "מעשר", "נטלת", "באומד", "ובמחשבה"]) ∧
    (estimate5603 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ומעשר", "קרייה", "רחמנא", "תרומה"]) ∧
    (estimate5603 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheCalledTeruma
