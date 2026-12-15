import VerifiedTalmud.Catalog
/-! 76b:6–7. The first flag marks a man with crushed testicles or a severed organ, the second a woman born Jewish. He may marry a convert or a freed maidservant. Ravina, the colleague of Rav Ashi, is entered as ravina-(i). The flags are as before. The latter clause forbids him only to a woman born Jewish, which would permit a Gibeonite; since the two inferences conflict, nothing about the Gibeonite can be learned from the mishna. -/
namespace Talmud.CrushedAndTheGibeoniteWoman
open Catalog

def paragraph6 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "והא", "אנן", "תנן", "פצוע", "דכא", "וכרות", "שפכה", "מותרים", "בגיורת", "ומשוחררת", "הא", "בנתינה", "אסירי"]
def paragraph7 : List String := ["א\"ל", "וליטעמיך", "אימא", "סיפא", "ואינן", "אסורין", "אלא", "מלבא", "בקהל", "הא", "בנתינה", "שרו", "אלא", "מהא", "ליכא", "למשמע", "מינה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev permittedTo (crushed bornJewish : Bool) : Bool := !crushed || !bornJewish

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 3 = ["מותרים", "בגיורת", "ומשוחררת"]) ∧
    (permittedTo c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 5 = ["ואינן", "אסורין", "אלא", "מלבא", "בקהל"]) ∧
    (permittedTo true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CrushedAndTheGibeoniteWoman
