import VerifiedTalmud.Catalog
/-! 43a:14. A wedding feast for a widow is modeled as forbidden through day 90 after her husband’s death; a betrothal feast is not restricted. It was a wedding feast, not a betrothal feast; the betrothal feast on day 90 would have been allowed. -/
namespace Talmud.RavaSpoiledTheNinetiethDayFeast
open Catalog

def words : List String := ["והא", "ההוא", "דעבד", "סעודת", "אירוסין", "ביום", "תשעים", "ואפסדיה", "רבא", "לסעודתיה", "ההיא", "סעודת", "נשואין", "הואי"]

abbrev feastAllowed (wedding : Bool) (day : Nat) : Bool := !wedding || decide (90 < day)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 2 = ["ביום", "תשעים"]) ∧
    (feastAllowed true 90 = false ∧ feastAllowed true 91 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["ההיא", "סעודת", "נשואין", "הואי"]) ∧
    (feastAllowed false 90 = true ∧ feastAllowed true 90 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaSpoiledTheNinetiethDayFeast
