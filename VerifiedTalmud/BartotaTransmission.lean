import VerifiedTalmud.Catalog
/-! 13a:9. Record the attribution stated in this paragraph. The chain recorded here has one link. The ruling is fixed in accordance with the transmitter. -/
namespace Talmud.BartotaTransmission
open Catalog

def words : List String := ["אמרו", "לא", "זזו", "משם", "עד", "שקבעו", "הלכה", "כרבי", "אלעזר", "בן", "יהודה", "איש", "ברתותא", "שאמר", "משום", "רבי", "יהושע"]

abbrev source (p : Person) : Option Person := if p = «rabbi-elazar-b-yehudah-of-bartota» then some «rabbi-yehoshua-b-hananyah» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yehudah-of-bartota» then decide ((words.drop 8).take 5 = ["אלעזר", "בן", "יהודה", "איש", "ברתותא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 4 = ["שאמר", "משום", "רבי", "יהושע"]) ∧
    (source «rabbi-elazar-b-yehudah-of-bartota» = some «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 9 = ["עד", "שקבעו", "הלכה", "כרבי", "אלעזר", "בן", "יהודה", "איש", "ברתותא"]) ∧
    (source «rabbi-yehoshua-b-hananyah» = none ∧ source «rabbi-elazar-b-yehudah-of-bartota» ≠ source «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BartotaTransmission
