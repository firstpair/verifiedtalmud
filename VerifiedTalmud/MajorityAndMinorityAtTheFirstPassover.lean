import VerifiedTalmud.Catalog
/-! 79a:13. The listed sufficient cases include a strict impure majority and the separate case of impure priests with a pure public. No ruling for equal halves is inferred. For a strict minority defer exactly the impure participants. Subtracting them from the community leaves the pure participants. -/
namespace Talmud.MajorityAndMinorityAtTheFirstPassover
open Catalog

def words : List String := ["מתני׳", "נטמא", "קהל", "או", "רובו", "או", "שהיו", "הכהנים", "טמאים", "והקהל", "טהורים", "יעשו", "בטומאה", "נטמא", "מיעוט", "הקהל", "הטהורין", "עושין", "את", "הראשון", "והטמאין", "עושין", "את", "השני:"]

abbrev collective123 (impure pure : Nat) (priests : Bool) := pure < impure ∨ (impure = 0 ∧ priests = true)
abbrev defer123 (impure pure : Nat) := if impure < pure then impure else 0

theorem textualCase (p : Nat) :
    ((words.drop 1).take 12 = ["נטמא", "קהל", "או", "רובו", "או", "שהיו", "הכהנים", "טמאים", "והקהל", "טהורים", "יעשו", "בטומאה"]) ∧
    (collective123 0 p true ∧ collective123 (p+1) p false) := by
  refine ⟨by decide, ?_⟩
  simp [collective123]

theorem consequence (i p : Nat) :
    ((words.drop 13).take 11 = ["נטמא", "מיעוט", "הקהל", "הטהורין", "עושין", "את", "הראשון", "והטמאין", "עושין", "את", "השני:"]) ∧
    (i < p → defer123 i p = i ∧ i+p-defer123 i p = p) := by
  refine ⟨by decide, ?_⟩
  intro h; simp [defer123,h]

end Talmud.MajorityAndMinorityAtTheFirstPassover
