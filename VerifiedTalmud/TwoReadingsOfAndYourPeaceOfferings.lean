import VerifiedTalmud.Catalog
import VerifiedTalmud.NaziritePeaceOfferingDeleted
/-! 14b:13. Use the stated comparison with peace offerings to transfer the restriction to daytime. This models the offered derivation alone. The teaching includes the nazirite’s peace offering. The objection in 14b:14 asks whether that case was already covered. Keep the timing analogy distinct from this proposed inclusion. -/
namespace Talmud.TwoReadingsOfAndYourPeaceOfferings
open Catalog

def words : List String := ["ולנסכיכם", "ולשלמיכם", "מקיש", "נסכים", "לשלמים", "מה", "שלמים", "ביום", "אף", "נסכים", "ביום", "ולשלמיכם", "לרבות", "שלמי", "נזיר"]

abbrev applies1750 (linkedToPeace dayOnly : Bool) := linkedToPeace && dayOnly
abbrev needed1750 := Talmud.NaziritePeaceOfferingDeleted.verseNeeded

theorem textualCase (linked : Bool) :
    ((words.drop 2).take 3 = ["מקיש", "נסכים", "לשלמים"] ∧
     (words.drop 5).take 6 = ["מה", "שלמים", "ביום", "אף", "נסכים", "ביום"]) ∧
    (applies1750 linked true = true ↔ linked = true) := by
  refine ⟨by decide, ?_⟩
  cases linked <;> decide

theorem consequence (covered : Bool) :
    ((words.drop 11).take 4 = ["ולשלמיכם", "לרבות", "שלמי", "נזיר"]) ∧
    (needed1750 covered true = true ↔ covered = false) := by
  refine ⟨by decide, ?_⟩
  cases covered <;> decide

end Talmud.TwoReadingsOfAndYourPeaceOfferings
