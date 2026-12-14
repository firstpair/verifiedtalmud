import VerifiedTalmud.Catalog
/-! 44a:1. The first flag marks a widow fit to marry a priest, the second that the brother performs halitza rather than levirate marriage. Halitza goes to the one already unfit, so that the fit one is not made unfit for the priesthood. The flags are as above. If he takes one in levirate marriage, he takes the fit one. -/
namespace Talmud.HalitzaForTheUnfitWife
open Catalog

def words : List String := ["היתה", "אחת", "כשרה", "ואחת", "פסולה", "אם", "היה", "חולץ", "חולץ", "לפסולה", "ואם", "היה", "מייבם", "מייבם", "לכשרה:"]

abbrev chosen (fitForPriest halitza : Bool) := if halitza then !fitForPriest else fitForPriest

theorem textualCase (x : Bool) :
    ((words.drop 5).take 5 = ["אם", "היה", "חולץ", "חולץ", "לפסולה"]) ∧
    (chosen false true = true ∧ chosen true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (f : Bool) :
    ((words.drop 10).take 5 = ["ואם", "היה", "מייבם", "מייבם", "לכשרה:"]) ∧
    (chosen true false = true ∧ chosen false false = false ∧ chosen f true = !chosen f false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalitzaForTheUnfitWife
