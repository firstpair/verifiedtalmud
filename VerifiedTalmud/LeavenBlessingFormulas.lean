import VerifiedTalmud.Catalog
/-! 7a:16. Record true for the infinitive wording and false for the wording with a noun. The paragraph adds that all accept the infinitive wording as looking forward. The reports still differ in what each transmits. -/
namespace Talmud.LeavenBlessingFormulas
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "הבודק", "צריך", "שיברך", "מאי", "מברך", "רב", "פפי", "אמר", "משמיה", "דרבא", "(אומר)", "לבער", "חמץ", "רב", "פפא", "אמר", "משמיה", "דרבא", "על", "ביעור", "חמץ", "בלבער", "כולי", "עלמא", "לא", "פליגי", "דודאי", "להבא", "משמע"]

abbrev infinitive (p : Person) : Option Bool := if p = «rav-pappi» then some true else if p = «rav-pappa» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-pappi» then decide ((words.drop 9).take 1 = ["פפי"]) else
  if p = «rav-pappa» then decide ((words.drop 17).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 5 = ["רב", "פפי", "אמר", "משמיה", "דרבא"] ∧
     (words.drop 14).take 10 = ["לבער", "חמץ", "רב", "פפא", "אמר", "משמיה", "דרבא", "על", "ביעור", "חמץ"]) ∧
    (infinitive «rav-pappi» = some true ∧ infinitive «rav-pappa» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["בלבער", "כולי", "עלמא", "לא", "פליגי"]) ∧
    (infinitive «rav-pappi» ≠ infinitive «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenBlessingFormulas
