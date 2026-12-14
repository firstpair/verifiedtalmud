import VerifiedTalmud.Catalog
/-! 15a:8–9. The flags record that the daughter was an aylonit and that he followed the House of Shammai. The Gemara rejects the second. The first tanna is inferred to hold that she was not an aylonit, which reopens the question. -/
namespace Talmud.RabbanGamlielsDaughtersRival
open Catalog

def paragraph8 : List String := ["ת\"ש", "מעשה", "בבתו", "של", "רבן", "גמליאל", "שהיתה", "נשואה", "לאבא", "אחיו", "ומת", "בלא", "בנים", "וייבם", "רבן", "גמליאל", "את", "צרתה", "ותסברא", "רבן", "גמליאל", "מתלמידי", "ב\"ש", "הוא"]
def paragraph9 : List String := ["אלא", "שאני", "בתו", "של", "רבן", "גמליאל", "דאילונית", "הואי", "הא", "מדקתני", "סיפא", "אחרים", "אומרים", "בתו", "של", "רבן", "גמליאל", "אילונית", "היתה", "מכלל", "דתנא", "קמא", "סבר", "לאו", "אילונית", "היתה"]

def words : List String := paragraph8 ++ paragraph9
abbrev rivalPermitted (aylonit followsShammai : Bool) := aylonit || followsShammai

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 13).take 5 = ["וייבם", "רבן", "גמליאל", "את", "צרתה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 9 = ["מעשה", "בבתו", "של", "רבן", "גמליאל", "שהיתה", "נשואה", "לאבא", "אחיו"]) ∧
    (rivalPermitted a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 35).take 8 = ["אחרים", "אומרים", "בתו", "של", "רבן", "גמליאל", "אילונית", "היתה"]) ∧
    (rivalPermitted a s = false ↔ a = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.RabbanGamlielsDaughtersRival
