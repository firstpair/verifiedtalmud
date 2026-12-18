import VerifiedTalmud.Catalog
/-! 98a:1. Kings shall see and arise; the flag says whether there is repentance. They bow; redemption comes regardless. -/
namespace Talmud.KingsShallSeeAndArise
open Catalog

def words : List String := ["מלכים", "יראו", "וקמו", "שרים", "וישתחוו"]

abbrev without2561 (repentance : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מלכים", "יראו", "וקמו"]) ∧
    (without2561 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["שרים", "וישתחוו"]) ∧
    (without2561 false = true ∧ without2561 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingsShallSeeAndArise
