import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117a:10. Model the objection to dating the first recital to the period of Micah’s idol. Its premise excludes simultaneous idol worship and inauguration of this praise. The aligned explanation places the idol in David’s time. If the proposed origin is no later than that period and coincidence is excluded, it must precede it. This argument alone cannot identify the precise occasion. -/
namespace Talmud.MicahsIdolAndTheDateOfHallel
open Catalog

def words : List String := ["ד\"א", "פסלו", "של", "מיכה", "עומד", "בבכי", "וישראל", "אומרים", "את", "ההלל:"]

abbrev compatible209 (idol firstRecital : Bool) := ¬ (idol = true ∧ firstRecital = true)

def inPassage (p : Person) : Bool :=
  if p = «micah-of-judges» then decide ((words.drop 3).take 1 = ["מיכה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «micah-of-judges» = true ∧
     (words.drop 1).take 5 = ["פסלו", "של", "מיכה", "עומד", "בבכי"] ∧
     (words.drop 6).take 4 = ["וישראל", "אומרים", "את", "ההלל:"]) ∧
    (compatible209 true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (origin david : Nat) :
    (inPassage «micah-of-judges» = true ∧
     (words.drop 6).take 4 = ["וישראל", "אומרים", "את", "ההלל:"]) ∧
    (origin ≤ david → origin ≠ david → origin < david) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MicahsIdolAndTheDateOfHallel
