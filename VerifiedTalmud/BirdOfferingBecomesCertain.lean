import VerifiedTalmud.Catalog
/-! 26b:8–9. The first flag marks rabbinic law, the second that she learned there was no birth. By Torah law the bird is permitted for benefit; burial is a rabbinic rule. The first flag records that she learned she certainly gave birth, the second that she learned it before the nape was pinched. -/
namespace Talmud.BirdOfferingBecomesCertain
open Catalog

def paragraph8 : List String := ["אלא", "מתניתין", "בנודע", "לה", "דלא", "ילדה", "ובדין", "הוא", "דמותרת", "בהנאה", "ומאי", "תקבר", "מדרבנן"]
def paragraph9 : List String := ["וכי", "איתמר", "דרב", "על", "האשה", "שהביאה", "חטאת", "העוף", "בספק", "אם", "עד", "שלא", "נמלקה", "נודע", "לה", "שילדה", "ודאי", "תעשה", "ודאי", "שממין", "שהביאה", "על", "לא", "הודע", "מביאה", "על", "הודע"]

def words : List String := paragraph8 ++ paragraph9
abbrev buryRequired (rabbinicLaw knownNoBirth : Bool) := rabbinicLaw && knownNoBirth
abbrev becomesCertain (knownBirth beforePinching : Bool) := knownBirth && beforePinching

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 15).take 3 = ["דרב", "על", "האשה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["ובדין", "הוא", "דמותרת", "בהנאה", "ומאי", "תקבר", "מדרבנן"]) ∧
    (buryRequired false true = false ∧ buryRequired true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 23).take 9 = ["עד", "שלא", "נמלקה", "נודע", "לה", "שילדה", "ודאי", "תעשה", "ודאי"]) ∧
    (becomesCertain k b = true ↔ (k = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

end Talmud.BirdOfferingBecomesCertain
