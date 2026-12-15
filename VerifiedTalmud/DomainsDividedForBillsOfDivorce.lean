import VerifiedTalmud.Catalog
/-! 79a:12–13. The flag marks one owner; the number counts areas (house, courtyard, roof). Rav Ḥisda holds that areas are separate domains for bills of divorce even under one owner. The flags mark that the bill reached the airspace of the roof and that the roof counts as hers. Rava cites the mishna: once it reaches the roof’s airspace she is divorced. -/
namespace Talmud.DomainsDividedForBillsOfDivorce
open Catalog

def paragraph12 : List String := ["אמר", "רב", "חסדא", "רשויות", "חלוקות", "בגיטין"]
def paragraph13 : List String := ["א\"ל", "רמי", "בר", "חמא", "לרבא", "מנא", "ליה", "לסבא", "הא", "א\"ל", "מתני'", "היא", "היתה", "עומדת", "על", "ראש", "הגג", "וזרקו", "לה", "כיון", "שהגיע", "גט", "לאויר", "הגג", "הרי", "זו", "מגורשת"]

def words : List String := paragraph12 ++ paragraph13
abbrev divided (sameOwner : Bool) (areas : Nat) : Bool := areas ≥ 2 || !sameOwner
abbrev divorced (reachedRoofAir roofHers : Bool) : Bool := reachedRoofAir && roofHers

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rami-b-hama» then decide ((words.drop 7).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["לרבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["רשויות", "חלוקות", "בגיטין"]) ∧
    (divided o 2 = true ∧ divided false 1 = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 8 = ["כיון", "שהגיע", "גט", "לאויר", "הגג", "הרי", "זו", "מגורשת"]) ∧
    (divorced true true = true ∧ divorced false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DomainsDividedForBillsOfDivorce
