import VerifiedTalmud.Catalog
/-! 21b:13. Assume a morning and an evening announcement on every counted day. False selects orphan property and true consecrated property. The remaining announcements are unchanged and schedules do not share announcements. -/
namespace Talmud.MorningAndEveningAppraisalNotices
open Catalog

def words : List String := ["מתני׳", "שום", "היתומים", "שלשים", "יום", "ושום", "ההקדש", "ששים", "יום", "ומכריזין", "בבקר", "ובערב:"]

abbrev notices (sacred : Bool) : Nat := 2 * (if sacred then 60 else 30)

theorem textualCase  :
    ((words.drop 1).take 11 = ["שום", "היתומים", "שלשים", "יום", "ושום", "ההקדש", "ששים", "יום", "ומכריזין", "בבקר", "ובערב:"]) ∧
    (notices false = 60 ∧ notices true = 120) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 1).take 8 = ["שום", "היתומים", "שלשים", "יום", "ושום", "ההקדש", "ששים", "יום"] ∧
     (words.drop 9).take 3 = ["ומכריזין", "בבקר", "ובערב:"]) ∧
    (n + notices true = n + notices false + 60) := by
  refine ⟨by decide, ?_⟩
  simp [notices, Nat.add_assoc]

end Talmud.MorningAndEveningAppraisalNotices
