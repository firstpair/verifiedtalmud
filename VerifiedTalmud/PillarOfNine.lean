import VerifiedTalmud.Catalog
/-! 8a:4–6. Measure in half-handbreadths. The remaining gap is under three handbreadths, which the first view counts toward ten and Rav Ashi does not. Heights are whole handbreadths. Below three people step on it, at nine they shift loads on it, and between the two they do neither. -/
namespace Talmud.PillarOfNine
open Catalog

def paragraph4 : List String := ["כפאה", "על", "פיה", "שבעה", "ומשהו", "חייב", "שבעה", "ומחצה", "פטור"]
def paragraph5 : List String := ["רב", "אשי", "אמר", "אפי'", "שבעה", "ומחצה", "חייב", "מ\"ט", "מחיצות", "לתוכן", "עשויות:"]
def paragraph6 : List String := ["אמר", "עולא", "עמוד", "תשעה", "ברה\"ר", "ורבים", "מכתפין", "עליו", "וזרק", "ונח", "על", "גביו", "חייב", "מ\"ט", "פחות", "משלשה", "מדרס", "דרסי", "ליה", "רבים", "משלשה", "ועד", "תשעה", "לא", "מדרס", "דרסי", "ליה", "ולא", "כתופי", "מכתפי", "תשעה", "ודאי", "מכתפין", "עילויה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev publicUse (height : Nat) : Bool := decide (height < 3) || decide (height = 9)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  if p = «ulla» then decide ((words.drop 21).take 1 = ["עולא"]) else
  false

theorem textualCase (h g : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 13).take 3 = ["שבעה", "ומחצה", "חייב"]) ∧
    (h = 15 → g = 20 - h → g = 5 ∧ g < 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 34).take 6 = ["פחות", "משלשה", "מדרס", "דרסי", "ליה", "רבים"] ∧
     (words.drop 50).take 4 = ["תשעה", "ודאי", "מכתפין", "עילויה"]) ∧
    (publicUse 2 = true ∧ publicUse 5 = false ∧ publicUse 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PillarOfNine
