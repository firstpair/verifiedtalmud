import VerifiedTalmud.Catalog
/-! 22a:5–6. First flag: the beams are a handbreadth wide; second: the object is under the same beam. Under a handbreadth-wide beam only what is under that beam is impure. First flag: the object is between them; second: it is above the upper beam in line with it. Both are impure. -/
namespace Talmud.BeamsAHandbreadthWide
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דכי", "אית", "ביה", "טפח", "אמרינן", "חבוט", "רמי", "וכי", "לית", "ביה", "לא", "אמרינן", "חבוט", "רמי", "דתנן", "קורות", "הבית", "והעלייה", "שאין", "עליהם", "מעזיבה", "והן", "מכוונות", "טומאה", "תחת", "אחת", "מהן", "תחתיה", "טמא"]
def paragraph6 : List String := ["בין", "התחתונה", "לעליונה", "ביניהן", "טמא", "על", "גבי", "העליונה", "כנגדה", "עד", "לרקיע", "טמא", "היו", "העליונות", "כבין", "התחתונות", "טומאה", "תחתיהן", "תחת", "כולן", "טמא", "על", "גביהן", "כנגדן", "עד", "לרקיע", "טמא"]

def words : List String := paragraph5 ++ paragraph6
abbrev impureUnder (wide sameBeam : Bool) : Bool := sameBeam || !wide
abbrev aboveImpure (between : Bool) (aboveUpper : Bool) : Bool := between || aboveUpper

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 6 = ["טומאה", "תחת", "אחת", "מהן", "תחתיה", "טמא"]) ∧
    (impureUnder true true = true ∧ impureUnder true false = false ∧ impureUnder false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["בין", "התחתונה", "לעליונה", "ביניהן", "טמא"]) ∧
    (aboveImpure true u = true ∧ aboveImpure false true = true ∧ aboveImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.BeamsAHandbreadthWide
