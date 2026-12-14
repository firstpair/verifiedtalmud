import VerifiedTalmud.Catalog
/-! 62b:8. Number the four birds 0 to 3 in the order named. True records a permitted bird. The numbering continues from the first pair. -/
namespace Talmud.BirdsAndTheirMnemonics
open Catalog

def words : List String := ["אמר", "רב", "שבור", "אנדרפטא", "שרי", "פירוז", "אנדרפטא", "אסור", "וסימניך", "פירוז", "רשיעא", "אמר", "רב", "הונא", "בוניא", "שרי", "פרוא", "אסיר", "וסימניך", "פרואה", "אמגושא"]

abbrev birdRuling (p : Person) (bird : Nat) : Option Bool := if p = «rav» then (if bird = 0 then some true else if bird = 1 then some false else none) else if p = «rav-huna» then (if bird = 2 then some true else if bird = 3 then some false else none) else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "שבור"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 2).take 6 = ["שבור", "אנדרפטא", "שרי", "פירוז", "אנדרפטא", "אסור"]) ∧
    (birdRuling «rav» 0 = some true ∧ birdRuling «rav» 1 = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 4 = ["בוניא", "שרי", "פרוא", "אסיר"]) ∧
    (birdRuling «rav-huna» 2 = some true ∧ birdRuling «rav-huna» 3 = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdsAndTheirMnemonics
