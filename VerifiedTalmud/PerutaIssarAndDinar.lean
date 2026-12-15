import VerifiedTalmud.Catalog
/-! 44b:7–8. The peruta is one-eighth of an Italian issar and the issar one twenty-fourth of a silver dinar, so a silver dinar is 24 × 8 = 192 perutot. A silver dinar is one twenty-fifth of a gold dinar, so a gold dinar is 25 × 192 = 4800 perutot. Rava infers that this tanna treats gold coins as currency of fixed value. -/
namespace Talmud.PerutaIssarAndDinar
open Catalog

def paragraph7 : List String := ["אמר", "רבא", "האי", "תנא", "סבר", "דהבא", "טבעא", "הוי", "דתניא", "פרוטה", "שאמרו", "אחד", "משמונה", "באיסר", "האיטלקי", "למאי", "נפקא", "מינה", "לקדושי", "אשה", "איסר", "אחד", "מעשרים", "וארבעה", "בדינר", "של", "כסף", "למאי", "נפקא", "מינה", "למקח", "וממכר"]
def paragraph8 : List String := ["דינר", "של", "כסף", "אחד", "מעשרים", "וחמשה", "בדינר", "של", "זהב", "למאי", "נפקא", "מינה", "לפדיון", "הבן"]

def words : List String := paragraph7 ++ paragraph8
abbrev perutot (issarsPerDinar perutaPerIssar : Nat) : Nat := issarsPerDinar * perutaPerIssar

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "האי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["אחד", "משמונה", "באיסר", "האיטלקי"]) ∧
    (perutot 24 8 = 192) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 35).take 6 = ["אחד", "מעשרים", "וחמשה", "בדינר", "של", "זהב"]) ∧
    (perutot 24 8 * 25 = 4800 ∧ perutot 25 (perutot 24 8) = 4800) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerutaIssarAndDinar
