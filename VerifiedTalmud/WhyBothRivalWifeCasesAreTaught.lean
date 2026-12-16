import VerifiedTalmud.Catalog
/-! 80b:16. The rival wife was herself eligible for levirate marriage and could have waited. The hypothetical narrow rule uses that fact alone. The two reported cases together extend the penalty to the apparent exemption where she was never presented as a candidate. -/
namespace Talmud.WhyBothRivalWifeCasesAreTaught
open Catalog

def words : List String := ["ואי", "אשמעי'", "הכא", "משום", "דקא", "רמיא", "קמיה", "אבל", "התם", "דלא", "רמיא", "קמיה", "אימא", "לא", "צריכא:"]

abbrev penalty618 (both eligible : Bool) := both || eligible

theorem textualCase (e : Bool) :
    ((words.drop 0).take 7 = ["ואי", "אשמעי'", "הכא", "משום", "דקא", "רמיא", "קמיה"]) ∧
    (penalty618 false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 7).take 8 = ["אבל", "התם", "דלא", "רמיא", "קמיה", "אימא", "לא", "צריכא:"]) ∧
    (penalty618 true e ≠ penalty618 false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhyBothRivalWifeCasesAreTaught
