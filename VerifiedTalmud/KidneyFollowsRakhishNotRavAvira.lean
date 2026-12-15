import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:1–2. The first flag says the kidney is diseased, the second that the halakha follows Rakhish bar Pappa, as the Western authorities told Rav Neḥunya. Following him it is a tereifa. The first flag says the perforation is at the thick end, the second that a layer the thickness of a gold dinar remains. Even per Rav Avira, only a complete perforation at the thick end makes it a tereifa. -/
namespace Talmud.KidneyFollowsRakhishNotRavAvira
open Catalog

def paragraph1 : List String := ["למקום", "חריץ", "והיכא", "מקום", "חריץ", "לחיורא", "דתותי", "מתני", "א\"ר", "נחוניא", "שאילתינהו", "לכולהו", "טרופאי", "דמערבא", "ואמרו", "לי", "הלכתא", "כרכיש", "בר", "פפא", "ולית", "הלכתא", "כרב", "עוירא"]
def paragraph2 : List String := ["(דרב", "עוירא", "נמי)", "לא", "אמרן", "אלא", "בקולשיה", "אבל", "בסומכיה", "טרפה", "ואי", "אישתייר", "ביה", "כעובי", "דינר", "זהב", "כשרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev tereifaKidney (diseased followRakhish : Bool) : Bool := diseased && followRakhish
abbrev spleenKosher (thickEnd dinarRemains : Bool) : Bool := !thickEnd || dinarRemains

def inPassage (p : Person) : Bool :=
  if p = «rakhish-b-pappa» then decide ((words.drop 17).take 3 = ["כרכיש", "בר", "פפא"]) else
  if p = «rav-avira» then decide ((words.drop 22).take 2 = ["כרב", "עוירא"]) else
  false

theorem textualCase  :
    (inPassage «rakhish-b-pappa» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 16).take 8 = ["הלכתא", "כרכיש", "בר", "פפא", "ולית", "הלכתא", "כרב", "עוירא"]) ∧
    (tereifaKidney true true = true ∧ tereifaKidney false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rakhish-b-pappa» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 32).take 9 = ["בסומכיה", "טרפה", "ואי", "אישתייר", "ביה", "כעובי", "דינר", "זהב", "כשרה"]) ∧
    (spleenKosher a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KidneyFollowsRakhishNotRavAvira
