import VerifiedTalmud.Catalog
/-! 39a:3. True for solar denotes sunlight and false denotes fire. Consider direct sun and an object heated by fire. Compare the two views on extending the restriction from fire-heated objects to sun-heated ones. -/
namespace Talmud.SolarHeatAndItsDerivatives
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בחמה", "דכ\"ע", "לא", "פליגי", "דשרי", "בתולדות", "האור", "כ\"ע", "לא", "פליגי", "דאסיר", "כי", "פליגי", "בתולדות", "החמה", "מר", "סבר", "גזרינן", "תולדות", "החמה", "אטו", "תולדות", "האור", "ומר", "סבר", "לא", "גזרינן:"]

abbrev allowedHeat (solar indirect decree : Bool) := solar && !(indirect && decree)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 14 = ["אמר", "רב", "נחמן", "בחמה", "דכ\"ע", "לא", "פליגי", "דשרי", "בתולדות", "האור", "כ\"ע", "לא", "פליגי", "דאסיר"]) ∧
    (allowedHeat true false d = true ∧ allowedHeat false true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 4 = ["כי", "פליגי", "בתולדות", "החמה"] ∧
     (words.drop 20).take 10 = ["גזרינן", "תולדות", "החמה", "אטו", "תולדות", "האור", "ומר", "סבר", "לא", "גזרינן:"]) ∧
    (allowedHeat s i true ≠ allowedHeat s i false ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.SolarHeatAndItsDerivatives
