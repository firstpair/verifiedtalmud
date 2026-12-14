import VerifiedTalmud.Catalog
/-! 76a:14–15. The gentile’s spit and grill become crusty and need heating until white-hot; the Temple utensils, in constant use, do not. In his view only crustiness counts. The Temple utensils absorbed permitted food that later became forbidden, while the gentile’s utensils absorbed forbidden food; in his view only absorption of a forbidden food requires the stronger purging. -/
namespace Talmud.CrustySpitAndAbsorbedPermittedFood
open Catalog

def paragraph14 : List String := ["רב", "פפא", "אמר", "האי", "קריד", "האי", "לא", "קריד"]
def paragraph15 : List String := ["רב", "אשי", "אמר", "לעולם", "כדאמרן", "מעיקרא", "הכא", "התירא", "בלע", "הכא", "איסורא", "בלע"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsWhiteHeat (sage : Person) (crusty absorbedForbidden : Bool) : Bool := if sage = «rav-pappa» then crusty else absorbedForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["האי", "קריד", "האי", "לא", "קריד"]) ∧
    (needsWhiteHeat «rav-pappa» c f = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (c f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 6 = ["הכא", "התירא", "בלע", "הכא", "איסורא", "בלע"]) ∧
    (needsWhiteHeat «rav-ashi» c f = f) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.CrustySpitAndAbsorbedPermittedFood
