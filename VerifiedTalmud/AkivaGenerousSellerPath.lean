import VerifiedTalmud.Catalog
/-! 64b:6–7. Rabbi Akiva holds that a seller sells generously, so one who kept a pit need not buy a path to it; the Rabbis hold that he sells sparingly and must. The first flag takes Rabbi Akiva’s view, the second says the seller kept a pit. A house needs privacy and a field suffers from trampling; each reason could fail for the other case, so each must be taught. The first flag says the house reason applies, the second that the field reason applies. -/
namespace Talmud.AkivaGenerousSellerPath
open Catalog

def paragraph6 : List String := ["הא", "תו", "למה", "לי", "אלא", "לאו", "הא", "קמ\"ל", "דרבי", "עקיבא", "סבר", "מוכר", "בעין", "יפה", "מוכר", "ורבנן", "סברי", "מוכר", "בעין", "רעה", "מוכר"]
def paragraph7 : List String := ["ודלמא", "אשמועינן", "בית", "וקא", "משמע", "לן", "שדה", "וצריכא", "דאי", "אשמועינן", "בית", "משום", "דבעי", "צניעותא", "אבל", "שדה", "אימא", "לא"]

def words : List String := paragraph6 ++ paragraph7
abbrev sellerBuysPath (akivaView retainedPit : Bool) : Bool := retainedPit && !akivaView
abbrev bothNeeded (houseReason fieldReason : Bool) : Bool := houseReason && fieldReason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 3 = ["דרבי", "עקיבא", "סבר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 7 = ["דרבי", "עקיבא", "סבר", "מוכר", "בעין", "יפה", "מוכר"]) ∧
    (sellerBuysPath true true = false ∧ sellerBuysPath false true = true ∧ sellerBuysPath a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 7 = ["משום", "דבעי", "צניעותא", "אבל", "שדה", "אימא", "לא"]) ∧
    (bothNeeded true true = true ∧ bothNeeded true false = false ∧ bothNeeded false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AkivaGenerousSellerPath
