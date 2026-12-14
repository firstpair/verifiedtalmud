import VerifiedTalmud.Catalog
/-! 25a:13–14. True records that it defiles by carrying. A true flag marks the presence of traces of the discharge. -/
namespace Talmud.SemenOfZavCarrying
open Catalog

def paragraph13 : List String := ["ומאן", "תנא", "דשמעת", "ליה", "דאמר", "שכבת", "זרע", "של", "זב", "מטמא", "במשא", "לא", "ר\"א", "ולא", "רבי", "יהושע", "דתנן", "שכבת", "זרע", "של", "זב", "מטמא", "במגע", "ואין", "מטמא", "במשא", "דברי", "רבי", "אליעזר", "ורבי", "יהושע", "אומר", "אף", "מטמא", "במשא", "לפי", "שאי", "אפשר", "בלא", "צחצוחי", "זיבה"]
def paragraph14 : List String := ["עד", "כאן", "לא", "קאמר", "רבי", "יהושע", "התם", "אלא", "שאי", "אפשר", "בלא", "צחצוחי", "זיבה", "הא", "לאו", "הכי", "לא", "אלא", "האי", "תנא", "הוא", "דתנן", "למעלה", "מהן"]

def words : List String := paragraph13 ++ paragraph14
abbrev byCarrying (p : Person) : Option Bool := if p = «rabbi-eliezer-b-hyrcanus» then some false else if p = «rabbi-yehoshua-b-hananyah» then some true else none
abbrev defiles (traces : Bool) := traces

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 15).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 14 = ["מטמא", "במגע", "ואין", "מטמא", "במשא", "דברי", "רבי", "אליעזר", "ורבי", "יהושע", "אומר", "אף", "מטמא", "במשא"]) ∧
    (byCarrying «rabbi-eliezer-b-hyrcanus» = some false ∧ byCarrying «rabbi-yehoshua-b-hananyah» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 49).take 9 = ["שאי", "אפשר", "בלא", "צחצוחי", "זיבה", "הא", "לאו", "הכי", "לא"]) ∧
    (defiles t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SemenOfZavCarrying
