import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:7–9. The first flag selects the view that is concerned for negligence, the second marks an offering that atones for those who must fund it. Its tanna is named only by an abbreviation. The flags mark the bull for an unwitting communal sin and the goats for idol worship. Both are included. -/
namespace Talmud.NegligenceAndAtonement
open Catalog

def paragraph7 : List String := ["אמר", "להו", "רב", "אשי", "אפי'", "תימא", "בתרייתא", "אחריתא", "כי", "קא", "חייש", "ר\"ש", "לפשיעה", "במילתא", "דלית", "בהו", "כפרה", "בגווה", "במילתא", "דאית", "להו", "כפרה", "בגווה", "לא", "חייש", "ר\"ש", "לפשיעה"]
def paragraph8 : List String := ["מאי", "הוי", "עלה"]
def paragraph9 : List String := ["א\"ל", "רבה", "זוטי", "לרב", "אשי", "ת\"ש", "דתניא", "(במדבר", "כח,", "ב)", "את", "קרבני", "לחמי", "לאשי", "ריח", "ניחוחי", "תשמרו", "להקריב", "לי", "במועדו", "לרבות", "פר", "העלם", "דבר", "של", "ציבור", "ושעירי", "עבודת", "כוכבים", "שבאין", "מתרומת", "הלשכה", "דברי", "ר\"ש:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev negligenceFeared (concernedView atonesForThem : Bool) := concernedView && !atonesForThem
abbrev fromChamber (communalBull idolatryGoats : Bool) := communalBull || idolatryGoats

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "להו", "רב", "אשי"]) else
  if p = «rabbah-zuti» then decide ((words.drop 31).take 2 = ["רבה", "זוטי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-zuti» = true ∧
     (words.drop 13).take 5 = ["במילתא", "דלית", "בהו", "כפרה", "בגווה"]) ∧
    (negligenceFeared true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b g : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-zuti» = true ∧
     (words.drop 50).take 12 = ["לרבות", "פר", "העלם", "דבר", "של", "ציבור", "ושעירי", "עבודת", "כוכבים", "שבאין", "מתרומת", "הלשכה"]) ∧
    (fromChamber b g = false ↔ (b = false ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.NegligenceAndAtonement
