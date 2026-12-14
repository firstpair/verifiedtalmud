import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 57b:8–9. Gaps are in cubits. The houses of a bow-shaped city link it into one, so it is measured from the bowstring even when the gap exceeds two thousand cubits; 3,000 stands for any such gap. The flag marks houses between the parts. Without them, a gap beyond the two thousand cubits of a Shabbat limit keeps the villages apart. -/
namespace Talmud.HousesJoinTheBowCity
open Catalog

def paragraph8 : List String := ["והא", "את", "הוא", "דאמרת", "כוותיה", "דרבא", "בריה", "דרבה", "בר", "רב", "הונא", "מסתברא", "דאמר", "יותר", "מאלפים", "אמה"]
def paragraph9 : List String := ["הכי", "השתא", "התם", "איכא", "בתים", "הכא", "ליכא", "בתים"]

def words : List String := paragraph8 ++ paragraph9
abbrev joinedAsOne (housesBetween : Bool) (gap : Nat) : Bool := housesBetween || decide (gap ≤ 2000)

def inPassage (p : Person) : Bool :=
  if p = «rava-b-rabbah-b-rav-huna» then decide ((words.drop 5).take 6 = ["דרבא", "בריה", "דרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rava-b-rabbah-b-rav-huna» = true ∧
     (words.drop 11).take 5 = ["מסתברא", "דאמר", "יותר", "מאלפים", "אמה"]) ∧
    (joinedAsOne true 3000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rava-b-rabbah-b-rav-huna» = true ∧
     (words.drop 18).take 6 = ["התם", "איכא", "בתים", "הכא", "ליכא", "בתים"]) ∧
    (joinedAsOne h 2001 = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HousesJoinTheBowCity
