import VerifiedTalmud.Catalog
/-! 109b:4–5. Fix an olive-bulk outside and an intact offering. The translation reads the abbreviation as Eliezer. Last part means that this portion completes the offering. The last olive-bulk completes a properly begun service. Losing part of the offering instead defeats liability under either reading. -/
namespace Talmud.TheLastOliveBulkAndCompletion
open Catalog

def paragraph4 : List String := ["מתני'", "הקומץ", "והלבונה", "והקטרת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "שהקריב", "מאחת", "מהן", "כזית", "בחוץ", "חייב", "ר\"א", "פוטר", "עד", "שיקריב", "את", "כולן", "וכולן", "שהקריב", "בפנים", "ושייר", "מהן", "כזית", "והקריבו", "בחוץ", "חייב"]
def paragraph5 : List String := ["וכולן", "שחסרו", "כל", "שהו", "והקריבו", "בחוץ", "פטור"]

def words : List String := paragraph4 ++ paragraph5
abbrev liable (eliezer missing lastPart : Bool) := !missing && (!eliezer || lastPart)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["ר\"א"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 12 = ["שהקריב", "מאחת", "מהן", "כזית", "בחוץ", "חייב", "ר\"א", "פוטר", "עד", "שיקריב", "את", "כולן"]) ∧
    (liable false false l ≠ liable true false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 6 = ["ושייר", "מהן", "כזית", "והקריבו", "בחוץ", "חייב"] ∧
     (words.drop 32).take 7 = ["וכולן", "שחסרו", "כל", "שהו", "והקריבו", "בחוץ", "פטור"]) ∧
    (liable e false true = true ∧ liable e true true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheLastOliveBulkAndCompletion
