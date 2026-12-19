import VerifiedTalmud.Catalog
/-! 86b:12–15. Use principal, heir and representative on each side. Adding her successors changes the husband’s options. Adding his successors then changes theirs against every covered target. Hold the exemption for the past fixed. If appointed to administer the estate after burial she answers to the heirs only for that subsequent administration. -/
namespace Talmud.ExtendingTheWaiverOfAnOath
open Catalog

def paragraph12 : List String := ["מתני׳", "כתב", "לה", "נדר", "ושבועה", "אין", "לי", "עליך", "אין", "יכול", "להשביעה", "אבל", "משביע", "הוא", "את", "יורשיה", "ואת", "הבאים", "ברשותה"]
def paragraph13 : List String := ["נדר", "ושבועה", "אין", "לי", "עליך", "ועל", "יורשיך", "ועל", "הבאים", "ברשותך", "אינו", "יכול", "להשביעה", "לא", "היא", "ולא", "יורשיה", "ולא", "את", "הבאים", "ברשותה", "אבל", "יורשיו", "משביעין", "אותה", "ואת", "יורשיה", "ואת", "הבאים", "ברשותה"]
def paragraph14 : List String := ["נדר", "ושבועה", "אין", "לי", "ולא", "ליורשי", "ולא", "לבאים", "ברשותי", "עליך", "ועל", "יורשיך", "ועל", "הבאים", "ברשותיך", "אינו", "יכול", "להשביעה", "לא", "הוא", "ולא", "יורשיו", "ולא", "הבאים", "ברשותו", "לא", "אותה", "ולא", "יורשיה", "ולא", "הבאים", "ברשותה"]
def paragraph15 : List String := ["הלכה", "מקבר", "בעלה", "לבית", "אביה", "או", "שחזרה", "לבית", "חמיה", "ולא", "נעשית", "אפוטרופיא", "אין", "היורשין", "משביעין", "אותה", "ואם", "נעשית", "אפוטרופיא", "היורשין", "משביעין", "אותה", "על", "העתיד", "לבא", "ואין", "משביעין", "אותה", "על", "מה", "שעבר:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
inductive Party where
  | principal | heir | agent
  deriving DecidableEq
inductive Text where
  | wife | herSide | bothSides
  deriving DecidableEq
def waived (t : Text) (claimant target : Party) := match t with
  | .wife => claimant == Party.principal && target == Party.principal
  | .herSide => claimant == Party.principal
  | .bothSides => true
def laterOath (appointed future : Bool) := appointed && future

theorem textualCase (c t : Party) :
    ((words.drop 3).take 5 = ["נדר", "ושבועה", "אין", "לי", "עליך"] ∧
     (words.drop 11).take 8 = ["אבל", "משביע", "הוא", "את", "יורשיה", "ואת", "הבאים", "ברשותה"] ∧
     (words.drop 21).take 8 = ["אין", "לי", "עליך", "ועל", "יורשיך", "ועל", "הבאים", "ברשותך"] ∧
     (words.drop 40).take 4 = ["אבל", "יורשיו", "משביעין", "אותה"] ∧
     (words.drop 51).take 7 = ["אין", "לי", "ולא", "ליורשי", "ולא", "לבאים", "ברשותי"] ∧
     (words.drop 74).take 7 = ["לא", "אותה", "ולא", "יורשיה", "ולא", "הבאים", "ברשותה"]) ∧
    ((waived .wife c t ≠ waived .herSide c t ↔ c = Party.principal ∧ t ≠ Party.principal) ∧ (waived .herSide c t ≠ waived .bothSides c t ↔ c ≠ Party.principal)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (assigned future : Bool) :
    ((words.drop 90).take 7 = ["ולא", "נעשית", "אפוטרופיא", "אין", "היורשין", "משביעין", "אותה"] ∧
     (words.drop 97).take 15 = ["ואם", "נעשית", "אפוטרופיא", "היורשין", "משביעין", "אותה", "על", "העתיד", "לבא", "ואין", "משביעין", "אותה", "על", "מה", "שעבר:"]) ∧
    (laterOath assigned future ≠ laterOath false future ↔ assigned = true ∧ future = true) := by
  refine ⟨by decide, ?_⟩
  cases assigned <;> cases future <;> decide

end Talmud.ExtendingTheWaiverOfAnOath
