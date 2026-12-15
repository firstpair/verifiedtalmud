import VerifiedTalmud.Catalog
/-! 86a:20. The first flag marks a minor, the second one who feels humiliation. An adult is owed it; the question is about a minor. The flags are as above. As Rav Pappa said, a minor who is humiliated when others humiliate him. -/
namespace Talmud.MinorFeelsHumiliation
open Catalog

def words : List String := ["וקטן", "בר", "בושת", "הוא", "אין", "כדאמר", "רב", "פפא", "דמיכלמו", "ליה", "ומיכלם", "הכא", "נמי"]

abbrev humiliationPaid (minor feelsShame : Bool) : Bool := !minor || feelsShame

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 3 = ["כדאמר", "רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["וקטן", "בר", "בושת", "הוא"]) ∧
    (humiliationPaid false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 3 = ["דמיכלמו", "ליה", "ומיכלם"]) ∧
    (humiliationPaid true true = true ∧ humiliationPaid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MinorFeelsHumiliation
