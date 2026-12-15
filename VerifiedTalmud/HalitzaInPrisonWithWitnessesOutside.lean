import VerifiedTalmud.Catalog
/-! 105b:15. Between him and her alone, without witnesses, nothing is known. Witnesses saw it from outside: in private it is known only with the second flag. -/
namespace Talmud.HalitzaInPrisonWithWitnessesOutside
open Catalog

def words : List String := ["מעשה", "שחלצו", "כו':", "בינו", "לבינה", "מי", "ידענא", "אמר", "רב", "יהודה", "אמר", "שמואל", "ועדים", "רואין", "אותו", "מבחוץ"]

abbrev known (inPrivate witnessesOutside : Bool) : Bool := !inPrivate || witnessesOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["בינו", "לבינה", "מי", "ידענא"]) ∧
    (known true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 4 = ["ועדים", "רואין", "אותו", "מבחוץ"]) ∧
    (known true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HalitzaInPrisonWithWitnessesOutside
