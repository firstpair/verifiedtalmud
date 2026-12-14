import VerifiedTalmud.Catalog
/-! 37a:4. The statement counts ten kinds. The words quoted here name three trees, cedar, acacia and myrtle. Number the kinds from zero. Myrtle is one of them on this reading. -/
namespace Talmud.TenKindsOfCedar
open Catalog

def words : List String := ["מאי", "ארז", "הדס", "כדרבה", "בר", "רב", "הונא", "דאמר", "רבה", "בר", "רב", "הונא", "אמרי", "בי", "רב", "עשרה", "מיני", "ארזים", "הן", "שנא'", "(ישעיהו", "מא,", "יט)", "אתן", "במדבר", "ארז", "שיטה", "והדס", "וגו':"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 8).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (t n : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 15).take 4 = ["עשרה", "מיני", "ארזים", "הן"]) ∧
    (t = 10 → n = 3 → t - n = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t k : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 3 = ["מאי", "ארז", "הדס"]) ∧
    (t = 10 → k < t → k + 1 ≤ 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenKindsOfCedar
