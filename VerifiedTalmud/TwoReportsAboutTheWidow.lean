import VerifiedTalmud.Catalog
/-! 42b:9. For this widow false denotes ḥalitza and true levirate marriage. The first report allows either. The other baraita retains ḥalitza alone for the same widow. -/
namespace Talmud.TwoReportsAboutTheWidow
open Catalog

def words : List String := ["וחולץ", "וחולצין", "לאשתו", "ומיבמים", "לאשתו", "ותניא", "אידך", "אשת", "טומטום", "חולצת", "ולא", "מתייבמת"]

abbrev allowed539 (second marriage : Bool) := !marriage || !second

theorem textualCase (m : Bool) :
    ((words.drop 1).take 4 = ["וחולצין", "לאשתו", "ומיבמים", "לאשתו"]) ∧
    (allowed539 false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 7).take 5 = ["אשת", "טומטום", "חולצת", "ולא", "מתייבמת"]) ∧
    (allowed539 false m ≠ allowed539 true m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoReportsAboutTheWidow
