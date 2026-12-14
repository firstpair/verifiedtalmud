import VerifiedTalmud.Catalog
/-! 55a:9–10. The first flag marks the property of a convert who died without heirs; the second marks Ravin’s version, which extends the rule to pe’a and impurity. Neither the reporter Rav Asi nor Ravin is linked, since the catalog has more than one candidate for each. A barrier that counts for pe’a divides the field in two, so pe’a is left from each part. -/
namespace Talmud.BoundariesInAConvertsEstate
open Catalog

def paragraph9 : List String := ["אמר", "רב", "אסי", "א\"ר", "יוחנן", "המצר", "והחצב", "מפסיקין", "בנכסי", "הגר", "אבל", "לענין", "פאה", "וטומאה", "לא", "כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "אפילו", "לפאה", "וטומאה"]
def paragraph10 : List String := ["פאה", "מאי", "היא", "דתנן", "ואלו", "מפסיקין", "לפאה", "הנחל", "והשלולית"]

def words : List String := paragraph9 ++ paragraph10
abbrev separates (convertCase ravinVersion : Bool) := convertCase || ravinVersion
abbrev peahPortions (barriers : Nat) (counts : Bool) : Nat := if counts then barriers + 1 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["א\"ר", "יוחנן", "המצר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["המצר", "והחצב", "מפסיקין", "בנכסי", "הגר"]) ∧
    (separates true r = true ∧ separates false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 5 = ["ואלו", "מפסיקין", "לפאה", "הנחל", "והשלולית"]) ∧
    (peahPortions 1 true = 2 ∧ peahPortions 1 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoundariesInAConvertsEstate
