import VerifiedTalmud.Catalog
/-! 4b:18. The sentence continues on 5a with damaged public cisterns. Among repair and new digging, the initial inference permits repair. The following explanation permits even new digging if the public needs it. The need flag represents that condition. -/
namespace Talmud.RepairingThePublicCisterns
open Catalog

def words : List String := ["ומתקנין", "את"]

abbrev allowed729 (repair urgent : Bool) := repair || urgent

theorem textualCase (r : Bool) :
    ((words.drop 0).take 2 = ["ומתקנין", "את"]) ∧
    (allowed729 r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 0).take 2 = ["ומתקנין", "את"]) ∧
    (allowed729 r true ≠ allowed729 r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepairingThePublicCisterns
