import VerifiedTalmud.Catalog
/-! 106b:11–12. The ban on benefit supplies a distinction for both orla and vineyard mixtures. The model tracks whether either named distinction can block the comparison. For Sabbatical produce the transfer of sanctity to proceeds supplies the second objection even without the first. -/
namespace Talmud.TwoDifferentObjectionsToAProposedSource
open Catalog

def paragraph11 : List String := ["מערלה", "וכלאי", "הכרם", "מה", "לערלה", "וכלאי", "הכרם", "שכן", "אסורין", "בהנאה"]
def paragraph12 : List String := ["משביעית", "מה", "לשביעית", "שכן", "תופסת", "דמיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev distinguished125 (benefitBar transfers : Bool) := benefitBar || transfers

theorem textualCase  :
    ((words.drop 0).take 3 = ["מערלה", "וכלאי", "הכרם"] ∧
     (words.drop 7).take 3 = ["שכן", "אסורין", "בהנאה"]) ∧
    (distinguished125 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 10).take 6 = ["משביעית", "מה", "לשביעית", "שכן", "תופסת", "דמיה"]) ∧
    (distinguished125 false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoDifferentObjectionsToAProposedSource
