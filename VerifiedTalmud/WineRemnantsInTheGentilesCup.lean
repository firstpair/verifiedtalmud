import VerifiedTalmud.Catalog
/-! 21b:8–9. The first flag marks an item resting on a base that may be moved, the second that the item is forbidden for all benefit. Rava permits moving the coal pan with its ashes though broken sticks lie on it. The flags are as before. The sticks are merely set aside, but the remnants of the gentile’s wine are forbidden for benefit, so the cup does not carry them. -/
namespace Talmud.WineRemnantsInTheGentilesCup
open Catalog

def paragraph8 : List String := ["ולטלטלינהו", "אגב", "כסא", "מי", "לא", "אמר", "רבא", "מטלטלין", "כנונא", "אגב", "קטמיה", "אע\"ג", "דאיכא", "עליה", "שברי", "עצים"]
def paragraph9 : List String := ["התם", "לאו", "איסורי", "הנאה", "נינהו", "הכא", "איסורי", "הנאה", "נינהו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev movableViaVessel (onPermittedBase benefitForbidden : Bool) := onPermittedBase && !benefitForbidden

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 4 = ["מי", "לא", "אמר", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["מטלטלין", "כנונא", "אגב", "קטמיה"]) ∧
    (movableViaVessel true false = true ∧ movableViaVessel false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["התם", "לאו", "איסורי", "הנאה", "נינהו", "הכא", "איסורי", "הנאה"]) ∧
    (movableViaVessel true true = false ∧ movableViaVessel true false = true ∧ movableViaVessel false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WineRemnantsInTheGentilesCup
