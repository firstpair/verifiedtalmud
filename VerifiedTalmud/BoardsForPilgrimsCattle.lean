import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:22. The flags mark use by festival pilgrims and use for cattle. Read with the baraita, the boards serve the cattle of pilgrims, so both conditions must hold. “Cattle” means the cattle of festival pilgrims; cattle of others, or pilgrims without the cattle condition, do not qualify. A person, as the passage continues, is treated separately. -/
namespace Talmud.BoardsForPilgrimsCattle
open Catalog

def words : List String := ["א\"ר", "יצחק", "בר", "אדא", "לא", "הותרו", "פסי", "ביראות", "אלא", "לעולי", "רגלים", "בלבד", "והתניא", "לא", "הותרו", "פסי", "ביראות", "אלא", "לגבי", "בהמה", "בלבד", "מאי", "בהמה", "בהמת", "עולי", "רגלים", "אבל", "אדם"]

abbrev boardsPermitted (forPilgrims forCattle : Bool) : Bool := forPilgrims && forCattle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-adda» then decide ((words.drop 1).take 5 = ["יצחק", "בר", "אדא", "לא", "הותרו"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rabbi-yitzhak-b-adda» = true ∧
     (words.drop 4).take 8 = ["לא", "הותרו", "פסי", "ביראות", "אלא", "לעולי", "רגלים", "בלבד"]) ∧
    (boardsPermitted p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rabbi-yitzhak-b-adda» = true ∧
     (words.drop 21).take 7 = ["מאי", "בהמה", "בהמת", "עולי", "רגלים", "אבל", "אדם"]) ∧
    (boardsPermitted p false = false ∧ boardsPermitted false c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.BoardsForPilgrimsCattle
