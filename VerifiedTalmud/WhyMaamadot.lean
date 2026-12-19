import VerifiedTalmud.Catalog
/-! 27a:3. Command the people. My offering. -/
namespace Talmud.WhyMaamadot
open Catalog

def words : List String := ["אלו", "הן", "מעמדות", "לפי", "שנאמר", "צו", "את", "בני", "ישראל", "כו':", "מאי", "קאמר", "ה\"ק", "אלו", "הן", "מעמדות", "ומה", "טעם", "תיקנו", "מעמדות", "לפי", "שנאמר", "(במדבר", "כח,", "ב)", "צו", "את", "בני", "ישראל", "ואמרת", "אליהם", "את", "קרבני", "לחמי", "לאשי"]

abbrev reason4139 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 4 = ["ומה", "טעם", "תיקנו", "מעמדות"]) ∧
    (reason4139 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 10 = ["צו", "את", "בני", "ישראל", "ואמרת", "אליהם", "את", "קרבני", "לחמי", "לאשי"]) ∧
    (reason4139 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyMaamadot
