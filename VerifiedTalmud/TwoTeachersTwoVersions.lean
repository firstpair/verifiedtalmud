import VerifiedTalmud.Catalog
/-! 30a:13. The map records only the pairing stated for him. The other teacher, Rav Huna bar Natan, teaches in accordance with Rava. The map keeps the two versions apart. -/
namespace Talmud.TwoTeachersTwoVersions
open Catalog

def words : List String := ["רב", "שימי", "בר", "אשי", "מתני", "כדאביי", "רב", "הונא", "בר", "נתן", "מתני", "כדרבא"]

abbrev follows (p : Person) : Option Person := if p = «rav-shimi-b-ashi» then some «abaye» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 3 = ["שימי", "בר", "אשי"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["כדאביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["כדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["רב", "שימי", "בר", "אשי", "מתני", "כדאביי"]) ∧
    (follows «rav-shimi-b-ashi» = some «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 2 = ["מתני", "כדרבא"]) ∧
    (follows «rav-shimi-b-ashi» ≠ some «rava» ∧ follows «abaye» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTeachersTwoVersions
