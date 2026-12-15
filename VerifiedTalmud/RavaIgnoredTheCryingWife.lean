import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 80b:2–3. Rav Pappa: it was not said explicitly in Rava’s name but inferred from an incident. Yehuda Mar bar Mareimar is taken as the catalog’s Yehuda bar Mareimar. Anyone the model marks as clarifying is Rav Pappa. Not because what was done is done, but because the maidservants were brought for household relief, and she still had it; the flags mark whether she kept the relief and whether the act was already done. -/
namespace Talmud.RavaIgnoredTheCryingWife
open Catalog

def paragraph2 : List String := ["אמר", "רב", "פפא", "הא", "דיהודה", "מר", "בר", "מרימר", "לאו", "בפירוש", "אתמר", "אלא", "מכללא", "אתמר", "דההיא", "איתתא", "דעיילה", "ליה", "לגברא", "תרתי", "אמהתא", "אזל", "גברא", "נסיב", "איתתא", "אחריתי", "עייל", "לה", "חדא", "מנייהו"]
def paragraph3 : List String := ["אתאי", "לקמיה", "דרבא", "צווחה", "לא", "אשגח", "בה", "מאן", "דחזא", "סבר", "משום", "דסבר", "מה", "שעשה", "עשוי", "ולא", "היא", "משום", "רווח", "ביתא", "והא", "קא", "רווח"]

def words : List String := paragraph2 ++ paragraph3
abbrev complaintUpheld (spaceGained _alreadyDone : Bool) : Bool := !spaceGained
abbrev clarified (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["דרבא"]) else
  if p = «yehudah-b-mareimar» then decide ((words.drop 4).take 4 = ["דיהודה", "מר", "בר", "מרימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «yehudah-b-mareimar» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "פפא"]) ∧
    (∀ p : Person, clarified p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «yehudah-b-mareimar» = true ∧
     (words.drop 47).take 6 = ["משום", "רווח", "ביתא", "והא", "קא", "רווח"]) ∧
    (complaintUpheld true d = false ∧ complaintUpheld false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavaIgnoredTheCryingWife
