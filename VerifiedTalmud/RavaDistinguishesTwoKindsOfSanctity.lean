import VerifiedTalmud.Catalog
/-! 29a:1–2. Represent the marriage analogy as inherent status and hold the absence of a divorce fixed. Leave the numbered Hamnuna identification open. Use Rava’s distinction at the end of the stipulated term. -/
namespace Talmud.RavaDistinguishesTwoKindsOfSanctity
open Catalog

def paragraph1 : List String := ["אמר", "ליה", "רב", "המנונא", "קדושה", "שבהן", "להיכן", "הלכה", "ומה", "אילו", "אמר", "לאשה", "היום", "את", "אשתי", "ולמחר", "אי", "את", "אשתי", "מי", "נפקא", "בלא", "גט"]
def paragraph2 : List String := ["אמר", "ליה", "רבא", "מי", "קא", "מדמית", "קדושת", "דמים", "לקדושת", "הגוף", "קדושת", "דמים", "פקעה", "בכדי", "קדושת", "הגוף", "לא", "פקעה", "בכדי"]

def words : List String := paragraph1 ++ paragraph2
abbrev persists (inherent termEnded released : Bool) := !released && (inherent || !termEnded)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 11 = ["היום", "את", "אשתי", "ולמחר", "אי", "את", "אשתי", "מי", "נפקא", "בלא", "גט"]) ∧
    (persists true d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["אמר", "ליה", "רבא"] ∧
     (words.drop 33).take 9 = ["קדושת", "דמים", "פקעה", "בכדי", "קדושת", "הגוף", "לא", "פקעה", "בכדי"]) ∧
    ((persists false d false ≠ persists true d false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavaDistinguishesTwoKindsOfSanctity
