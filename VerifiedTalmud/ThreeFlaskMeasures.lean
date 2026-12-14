import VerifiedTalmud.Catalog
/-! 84a:6. Compare the stated capacities in kav. Use the variant of three kav recorded for Rabbi Yoḥanan. -/
namespace Talmud.ThreeFlaskMeasures
open Catalog

def words : List String := ["א\"ר", "יוחנן", "איבריה", "דר'", "ישמעאל", "[בר'", "יוסי]", "כחמת", "בת", "תשע", "קבין", "אמר", "רב", "פפא", "איבריה", "דרבי", "יוחנן", "כחמת", "בת", "חמשת", "קבין", "ואמרי", "לה", "בת", "שלשת", "קבין", "דרב", "פפא", "גופיה", "כי", "דקורי", "דהרפנאי"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["איבריה", "דרבי", "יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 1 = ["פפא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 4 = ["כחמת", "בת", "תשע", "קבין"] ∧
     (words.drop 17).take 4 = ["כחמת", "בת", "חמשת", "קבין"]) ∧
    (a = 9 → b = 5 → a - b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 21).take 5 = ["ואמרי", "לה", "בת", "שלשת", "קבין"]) ∧
    (a = 9 → c = 3 → a = 3*c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeFlaskMeasures
