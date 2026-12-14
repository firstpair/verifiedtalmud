import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77b:11. The flag marks keeping the hand beneath the hem of the cloak. Rav and Shmuel are cited for the rule. In the first version Rav Yehuda answers; in the second, Rav Shmuel bar Rav Yehuda cites a baraita. -/
namespace Talmud.CrossingTheRiverToAsk
open Catalog

def words : List String := ["רב", "יהודה", "ורב", "שמואל", "בר", "רב", "יהודה", "הוו", "קיימי", "אגודא", "דנהר", "(פפא)", "אמברא", "דחצדד", "והוה", "קאי", "רמי", "בר", "פפא", "מהך", "גיסא", "רמא", "להו", "קלא", "מהו", "למיעבר", "למיתי", "לגבייכו", "למשאל", "שמעתא", "א\"ל", "רב", "יהודה", "רב", "ושמואל", "דאמרי", "תרוייהו", "עובר", "ובלבד", "שלא", "יוציא", "ידו", "מתחת", "חפת", "חלוקו", "איכא", "דאמרי", "א\"ל", "רב", "שמואל", "בר", "רב", "יהודה", "תנינא", "עובר", "ובלבד", "שלא", "יוציא", "ידו", "מתחת", "חפת", "חלוקו"]

abbrev mayCross (handUnderHem : Bool) := handUnderHem
abbrev answerer (firstVersion : Bool) : Person := if firstVersion then «rav-yehudah-b-yechezkel» else «rav-shmuel-b-yehudah»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["רב", "יהודה", "ורב", "שמואל"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 3).take 5 = ["שמואל", "בר", "רב", "יהודה", "הוו"]) else
  if p = «rami-b-pappa» then decide ((words.drop 16).take 3 = ["רמי", "בר", "פפא"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["רב", "ושמואל", "דאמרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 3 = ["ושמואל", "דאמרי", "תרוייהו"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rami-b-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 37).take 8 = ["עובר", "ובלבד", "שלא", "יוציא", "ידו", "מתחת", "חפת", "חלוקו"]) ∧
    (mayCross h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rami-b-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 45).take 2 = ["איכא", "דאמרי"]) ∧
    (answerer true = «rav-yehudah-b-yechezkel» ∧ answerer false = «rav-shmuel-b-yehudah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrossingTheRiverToAsk
