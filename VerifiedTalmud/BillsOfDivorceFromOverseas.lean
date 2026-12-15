import VerifiedTalmud.Catalog
/-! 18a:3. Months are numbered from Nisan (1) to Tishrei (7). Written in Nisan and arriving in Tishrei, it is six months late, so dating from the writing seems to defeat the decree. The first flag says the bill came from overseas, the second that it was publicized. Such bills are publicized, so there is no concern. -/
namespace Talmud.BillsOfDivorceFromOverseas
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "גיטין", "הבאים", "ממדינת", "הים", "דמיכתבי", "בניסן", "ולא", "מטו", "עד", "תשרי", "מה", "הועילו", "חכמים", "בתקנתם", "אמר", "ליה", "הנהו", "קלא", "אית", "להו"]

abbrev delay (written arrived : Nat) : Nat := arrived - written
abbrev concern (overseas publicized : Bool) : Bool := overseas && !publicized

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["דמיכתבי", "בניסן", "ולא", "מטו", "עד", "תשרי"]) ∧
    (delay 1 7 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 4 = ["הנהו", "קלא", "אית", "להו"]) ∧
    (concern o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BillsOfDivorceFromOverseas
