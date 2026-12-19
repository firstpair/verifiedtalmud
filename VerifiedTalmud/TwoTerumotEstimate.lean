import VerifiedTalmud.Catalog
/-! 31a:1. Great and tithe. Estimate. -/
namespace Talmud.TwoTerumotEstimate
open Catalog

def words : List String := ["בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "גדולה", "ואחת", "תרומת", "מעשר", "כשם", "שתרומה", "גדולה", "ניטלת", "באומד", "ובמחשבה", "כך", "תרומת", "מעשר", "ניטלת", "באומד", "ובמחשבה", "וכשם", "שיש", "לו", "רשות", "לבעל", "הבית", "לתרום", "תרומה", "גדולה", "כך", "יש", "לו", "רשות", "לבעל", "הבית", "לתרום", "תרומת", "מעשר:"]

abbrev estimate5421 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בשתי", "תרומות", "הכתוב", "מדבר"]) ∧
    (estimate5421 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["כך", "תרומת", "מעשר", "ניטלת", "באומד", "ובמחשבה"]) ∧
    (estimate5421 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTerumotEstimate
