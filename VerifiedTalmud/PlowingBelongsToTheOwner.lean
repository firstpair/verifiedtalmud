import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 91a:4–5. The first flag says the ox is tam, the second that the owner fled after testimony; then the monetary case could be judged first and paid from the ox’s plowing. The flag says the ox belongs to the owner in question; Rav Mari son of Rav Kahana infers that the ox’s plowing belongs to its owner. -/
namespace Talmud.PlowingBelongsToTheOwner
open Catalog

def paragraph4 : List String := ["סוף", "סוף", "מהיכא", "משתלם", "מרידיא", "אי", "הכי", "תם", "נדייניה", "דיני", "ממונות", "ברישא", "ונשתלם", "מרידיא", "והדר", "נדייניה", "דיני", "נפשות"]
def paragraph5 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "זאת", "אומרת", "רידייא", "עלייה", "דמרה", "הוא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev monetaryFirst (tam fledAfterTestimony : Bool) : Bool := tam && fledAfterTestimony
abbrev plowingIsOwners (p : Person) (ownersOx : Bool) : Bool := decide (p = «rav-mari-b-rav-kahana») && ownersOx

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 19).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 5).take 7 = ["אי", "הכי", "תם", "נדייניה", "דיני", "ממונות", "ברישא"]) ∧
    (monetaryFirst a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 24).take 6 = ["זאת", "אומרת", "רידייא", "עלייה", "דמרה", "הוא:"]) ∧
    (plowingIsOwners «rav-mari-b-rav-kahana» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PlowingBelongsToTheOwner
