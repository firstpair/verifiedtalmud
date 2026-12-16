import VerifiedTalmud.Catalog
/-! 25b:19–22. The house is the paid precedent. The assessed redemption sum is transferred to the case of priests entering the ancestral field at Jubilee. Shimon uses the free precedent of the Shavuot lambs. Yehuda selects the house as another maintenance dedication. For any positive assessment their amounts differ. -/
namespace Talmud.TheTwoHolyPrecedentsForTheJubileeField
open Catalog

def paragraph19 : List String := ["גמ׳", "מ\"ט", "דרבי", "יהודה", "גמר", "קודש", "קודש", "ממקדיש", "בית"]
def paragraph20 : List String := ["מה", "להלן", "בדמים", "אף", "כאן", "בדמים"]
def paragraph21 : List String := ["ור\"ש", "גמר", "קודש", "קודש", "מכבשי", "עצרת", "מה", "להלן", "בחנם", "אף", "כאן", "בחנם"]
def paragraph22 : List String := ["ורבי", "[יהודה]", "נמי", "ניליף", "מכבשי", "עצרת", "דנין", "קדשי", "בדק", "הבית"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev payment122 (house : Bool) (value : Nat) := if house then value else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["דרבי", "יהודה", "גמר", "קודש", "קודש", "ממקדיש", "בית"] ∧
     (words.drop 9).take 6 = ["מה", "להלן", "בדמים", "אף", "כאן", "בדמים"]) ∧
    (payment122 true v = v) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (v : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 6 = ["ור\"ש", "גמר", "קודש", "קודש", "מכבשי", "עצרת"] ∧
     (words.drop 21).take 6 = ["מה", "להלן", "בחנם", "אף", "כאן", "בחנם"] ∧
     (words.drop 33).take 4 = ["דנין", "קדשי", "בדק", "הבית"]) ∧
    (payment122 true v ≠ payment122 false v ↔ 0 < v) := by
  refine ⟨by decide, ?_⟩
  simp [payment122]; omega

end Talmud.TheTwoHolyPrecedentsForTheJubileeField
