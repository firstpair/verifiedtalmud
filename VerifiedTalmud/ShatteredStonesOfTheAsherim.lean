import VerifiedTalmud.Catalog
/-! 54a:1. Ḥizkiyya reads Isaiah 27:9: once the altar stones are like limestone beaten to pieces, the asherim and sun images shall rise no more. The first flag marks shattered stones, the second that idols are present. If the stones are not beaten to pieces, the asherim still stand, so the idolatrous objects are not nullified. -/
namespace Talmud.ShatteredStonesOfTheAsherim
open Catalog

def words : List String := ["אמר", "חזקיה", "מאי", "קרא", "(ישעיהו", "כז,", "ט)", "בשומו", "כל", "אבני", "מזבח", "כאבני", "גיר", "מנופצות", "לא", "יקומו", "אשרים", "וחמנים", "אי", "איכא", "כאבני", "גיר", "מנופצות", "לא", "יקומון", "אשרים", "וחמנים", "אי", "לאו", "יקומו"]

abbrev asherimRemain (stonesShattered idolsPresent : Bool) : Bool := idolsPresent && !stonesShattered

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 20).take 5 = ["כאבני", "גיר", "מנופצות", "לא", "יקומון"]) ∧
    (asherimRemain true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 27).take 3 = ["אי", "לאו", "יקומו"]) ∧
    (asherimRemain false true = true ∧ asherimRemain s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShatteredStonesOfTheAsherim
