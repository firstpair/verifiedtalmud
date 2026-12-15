import VerifiedTalmud.Catalog
/-! 47b:10–11. The first flag marks the eighth day, the second Rav Naḥman’s view. Rav Naḥman says one recites it; Rav Sheshet says one does not, and the halakha is that one recites it. A baraita is taught in accordance with Rav Naḥman: on the eighth day one recites the blessing. -/
namespace Talmud.TimeBlessingOnTheEighthDay
open Catalog

def paragraph10 : List String := ["מאי", "הוי", "עלה", "רב", "נחמן", "אמר", "אומרים", "זמן", "בשמיני", "של", "חג", "ורב", "ששת", "אמר", "אין", "אומרים", "זמן", "בשמיני", "של", "חג", "והלכתא", "אומרים", "זמן", "בשמיני", "של", "חג"]
def paragraph11 : List String := ["תניא", "כוותי'", "דרב", "נחמן", "שמיני"]

def words : List String := paragraph10 ++ paragraph11
abbrev saysTime (eighthDay followsNahman : Bool) : Bool := !eighthDay || followsNahman

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 11).take 3 = ["ורב", "ששת", "אמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 8 = ["רב", "נחמן", "אמר", "אומרים", "זמן", "בשמיני", "של", "חג"]) ∧
    (saysTime true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 4 = ["תניא", "כוותי'", "דרב", "נחמן"]) ∧
    (saysTime true true = true ∧ saysTime true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TimeBlessingOnTheEighthDay
