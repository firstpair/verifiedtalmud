import VerifiedTalmud.Catalog
/-! 139b:10. Complete the question with Rava’s answer on 140a. If the estate exceeds the daughters’ needs through majority but falls short of combined needs, the sons receive a positive remainder below their own needs. Reserve at most what is present for the daughters. The two shares exactly exhaust the estate, even when the daughters’ own needs exceed it. -/
namespace Talmud.InsufficientEstateAndTheRemainder
open Catalog

def words : List String := ["ואי", "ליכא", "לאלו", "ואלו", "עד", "שיבגרו"]

abbrev daughters152 (estate need : Nat) := min estate need
abbrev sons152 (estate need : Nat) := estate - need

theorem textualCase (d e s : Nat) :
    ((words.drop 0).take 6 = ["ואי", "ליכא", "לאלו", "ואלו", "עד", "שיבגרו"]) ∧
    (d < e → e < d + s → 0 < sons152 e d ∧ sons152 e d < s) := by
  refine ⟨by decide, ?_⟩
  unfold sons152; omega

theorem consequence (e d : Nat) :
    ((words.drop 2).take 4 = ["לאלו", "ואלו", "עד", "שיבגרו"]) ∧
    (daughters152 e d + sons152 e d = e) := by
  refine ⟨by decide, ?_⟩
  unfold daughters152 sons152; omega

end Talmud.InsufficientEstateAndTheRemainder
