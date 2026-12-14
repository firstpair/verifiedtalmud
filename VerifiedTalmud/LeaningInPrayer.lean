import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34b:4–6. The flag marks leaning to the side. A true flag marks the beginning of the blessing, taken here as the praised case. The answer names the two positions without assigning them explicitly. -/
namespace Talmud.LeaningInPrayer
open Catalog

def paragraph4 : List String := ["אמר", "רב", "חייא", "בריה", "דרב", "הונא", "חזינא", "להו", "לאביי", "ורבא", "דמצלו", "אצלויי"]
def paragraph5 : List String := ["תני", "חדא", "הכורע", "בהודאה", "הרי", "זה", "משובח", "ותניא", "אידך", "הרי", "זה", "מגונה"]
def paragraph6 : List String := ["לא", "קשיא", "הא", "בתחלה", "הא", "לבסוף"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fullProstration (leaning : Bool) := !leaning
abbrev praised (atStart : Bool) := atStart

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-huna» then decide ((words.drop 2).take 4 = ["חייא", "בריה", "דרב", "הונא"]) else
  if p = «abaye» then decide ((words.drop 8).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["ורבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["חזינא", "להו", "לאביי", "ורבא", "דמצלו", "אצלויי"]) ∧
    (fullProstration l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["הכורע", "בהודאה", "הרי", "זה", "משובח"] ∧
     (words.drop 26).take 4 = ["הא", "בתחלה", "הא", "לבסוף"]) ∧
    (praised a ≠ praised b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LeaningInPrayer
