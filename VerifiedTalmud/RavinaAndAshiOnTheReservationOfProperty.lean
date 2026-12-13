import VerifiedTalmud.Catalog
/-! 150a:8. Compare any retained land with the particular unallocated exception in Shimon’s formulation. Assuming the latter counts as a reservation, only a reservation lacking that wording distinguishes the tests. Within the two modeled grounds, both negative decisions force both forms of reservation. This checks the logical comparison only. -/
namespace Talmud.RavinaAndAshiOnTheReservationOfProperty
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "תא", "שמע", "הכותב", "(לעבדו", "כל", "נכסיו)", "יצא", "בן", "חורין", "שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "בן", "חורין", "ר'", "שמעון", "אומר", "לעולם", "הוא", "בן", "חורין", "עד", "שיאמר", "כל", "נכסי", "נתונין", "לפלוני", "עבדי", "חוץ", "מאחד", "מרבוא", "שבהן"]

def free (narrow kept broad : Bool) := if narrow then !broad else !kept

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 1 = ["שמעון"]) else
  false

theorem textualCase (r b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 4 = ["שייר", "קרקע", "כל", "שהוא"] ∧
     (words.drop 17).take 4 = ["לא", "יצא", "בן", "חורין"] ∧
     (words.drop 28).take 4 = ["עד", "שיאמר", "כל", "נכסי"]) ∧
    ((b = true → r = true) → (free true r b ≠ free false r b ↔ r = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence (r b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 3 = ["יצא", "בן", "חורין"] ∧
     (words.drop 35).take 4 = ["חוץ", "מאחד", "מרבוא", "שבהן"]) ∧
    ((free true r b = false ∧ free false r b = false) ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.RavinaAndAshiOnTheReservationOfProperty
