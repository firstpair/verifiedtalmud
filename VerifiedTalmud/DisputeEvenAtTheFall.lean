import VerifiedTalmud.Catalog
/-! 29a:14–16. The first flag takes his words literally; the second marks damage at the moment of the fall rather than afterwards. Read as “even at the time of the fall”, the dispute covers damage both at the fall and after it, in line with Abaye. -/
namespace Talmud.DisputeEvenAtTheFall
open Catalog

def paragraph14 : List String := ["רבי", "אלעזר", "אמר", "בשעת", "נפילה", "מחלוקת"]
def paragraph15 : List String := ["אבל", "לאחר", "נפילה", "מאי", "דברי", "הכל", "פטור", "והא", "איכא", "ר\"מ", "דמחייב", "אלא", "מאי", "דברי", "הכל", "חייב", "והא", "איכא", "רבנן", "דפטרי"]
def paragraph16 : List String := ["אלא", "מאי", "בשעת", "נפילה", "אף", "בשעת", "נפילה", "וקמשמע", "לן", "כדאביי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev inDispute (literalReading atFall : Bool) := !literalReading || atFall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["רבי", "אלעזר", "אמר"]) else
  if p = «abaye» then decide ((words.drop 35).take 1 = ["כדאביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["בשעת", "נפילה", "מחלוקת"]) ∧
    (inDispute true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 6 = ["אף", "בשעת", "נפילה", "וקמשמע", "לן", "כדאביי"]) ∧
    (inDispute false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DisputeEvenAtTheFall
