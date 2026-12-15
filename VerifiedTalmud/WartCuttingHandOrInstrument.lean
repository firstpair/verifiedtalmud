import VerifiedTalmud.Catalog
/-! 68b:2–4. The first flag says the cutting is in the Temple, the second that it is done with an instrument. A wart may be cut in the Temple but not elsewhere; with an instrument it is forbidden in both places. Rabbi Elazar and Rabbi Yosei bar Ḥanina disagree; the Gemara does not say which holds which view. The one who distinguishes hand from instrument says a dry wart simply crumbles, so removing it by hand is allowed even outside the Temple. Removing a moist one by hand is allowed only in the Temple. -/
namespace Talmud.WartCuttingHandOrInstrument
open Catalog

def paragraph2 : List String := ["הרכבתו", "והבאתו", "וכו':", "ורמינהו", "חותכין", "יבלת", "במקדש", "אבל", "לא", "במדינה", "ואם", "בכלי", "כאן", "וכאן", "אסור"]
def paragraph3 : List String := ["ר'", "אלעזר", "ור'", "יוסי", "בר", "חנינא", "חד", "אמר", "אידי", "ואידי", "ביד", "הא", "בלחה", "הא", "ביבשה", "וחד", "אמר", "אידי", "ואידי", "בלחה", "ולא", "קשיא", "הא", "ביד", "הא", "בכלי"]
def paragraph4 : List String := ["ולמאן", "דאמר", "הא", "ביד", "הא", "בכלי", "מאי", "טעמא", "לא", "אמר", "אידי", "ואידי", "ביד", "ולא", "קשיא", "הא", "בלחה", "הא", "ביבשה", "אמר", "לך", "יבשה", "מפרך", "פריכא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev permittedCut (temple instrument : Bool) : Bool := temple && !instrument
abbrev allowedInCountry (dry instrument : Bool) : Bool := dry && !instrument
abbrev allowedInTemple (dry instrument : Bool) : Bool := !instrument

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 17).take 4 = ["ור'", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (t i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 11 = ["חותכין", "יבלת", "במקדש", "אבל", "לא", "במדינה", "ואם", "בכלי", "כאן", "וכאן", "אסור"]) ∧
    (permittedCut t i = true ↔ t = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 60).take 5 = ["אמר", "לך", "יבשה", "מפרך", "פריכא"]) ∧
    (allowedInCountry true false = true ∧ allowedInCountry false false = false ∧ allowedInTemple false false = true ∧ allowedInTemple false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WartCuttingHandOrInstrument
