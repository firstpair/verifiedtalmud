import VerifiedTalmud.Catalog
/-! 81b:6. The flags mark that she asked to sit with them and that they refused. The flags mark her binding word and their freeing word. Once bound, the boat moves only if they free it. -/
namespace Talmud.MatronStoppedTheBoat
open Catalog

def words : List String := ["מאי", "כשפים", "כי", "הא", "דרב", "חסדא", "ורבה", "בר", "רב", "הונא", "הוו", "קא", "אזלי", "בארבא", "אמרה", "להו", "ההיא", "מטרוניתא", "אותבן", "בהדייכו", "ולא", "אותבוה", "אמרה", "איהי", "מילתא", "אסרתה", "לארבא", "אמרו", "אינהו", "מילתא", "שריוהא", "אמרה", "להו", "מאי", "איעביד", "לכו"]

abbrev provoked (askedSeat refused : Bool) := askedSeat && refused
abbrev boatMoves (bound freed : Bool) := !bound || freed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 6).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 14).take 8 = ["אמרה", "להו", "ההיא", "מטרוניתא", "אותבן", "בהדייכו", "ולא", "אותבוה"]) ∧
    (provoked a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 22).take 5 = ["אמרה", "איהי", "מילתא", "אסרתה", "לארבא"] ∧
     (words.drop 27).take 4 = ["אמרו", "אינהו", "מילתא", "שריוהא"]) ∧
    (boatMoves true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MatronStoppedTheBoat
