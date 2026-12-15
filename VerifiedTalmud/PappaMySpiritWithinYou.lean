import VerifiedTalmud.Catalog
/-! 32a:4. The first flag marks God placing His spirit within them, the second their own willingness. Once God gives His spirit, they walk in His statutes, whatever their will. God says He will cause them to walk in His statutes; without the spirit and without their will they would not. -/
namespace Talmud.PappaMySpiritWithinYou
open Catalog

def words : List String := ["רב", "פפא", "אמר", "מהכא", "(יחזקאל", "לו,", "כז)", "ואת", "רוחי", "אתן", "בקרבכם", "ועשיתי", "את", "אשר", "בחקי", "תלכו"]

abbrev walksInStatutes (spiritGiven willing : Bool) : Bool := spiritGiven || willing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 4 = ["ואת", "רוחי", "אתן", "בקרבכם"]) ∧
    (walksInStatutes true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 5 = ["ועשיתי", "את", "אשר", "בחקי", "תלכו"]) ∧
    (walksInStatutes false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaMySpiritWithinYou
