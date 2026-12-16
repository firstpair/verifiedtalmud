import VerifiedTalmud.Catalog
/-! 39a:2. Compare the two attachments at Torah level. If one insertion sufficed and did not constitute joining wool to linen, the minimum attachment would require no special permission. Assume the express permission is needed for the minimum attachment. Once a single insertion is excluded as a joining, the knot must belong to the Torah requirement. -/
namespace Talmud.RabbahsArgumentForTheUpperKnot
open Catalog

def words : List String := ["ואמר", "רבה", "שמע", "מינה", "קשר", "עליון", "דאורייתא", "דאי", "ס\"ד", "דרבנן", "מאי", "איצטריך", "למישרי", "סדין", "בציצית", "פשיטא", "התוכף", "תכיפה", "אחת", "אינו", "חיבור", "אלא", "שמע", "מינה", "דאורייתא"]

abbrev needs179 (knot singleJoins : Bool) := knot || singleJoins

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 8 = ["דאי", "ס\"ד", "דרבנן", "מאי", "איצטריך", "למישרי", "סדין", "בציצית"] ∧
     (words.drop 16).take 5 = ["התוכף", "תכיפה", "אחת", "אינו", "חיבור"]) ∧
    (needs179 false j = false ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 9 = ["התוכף", "תכיפה", "אחת", "אינו", "חיבור", "אלא", "שמע", "מינה", "דאורייתא"]) ∧
    ((needs179 k false = true ↔ k = true) ∧ needs179 false true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RabbahsArgumentForTheUpperKnot
