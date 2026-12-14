import VerifiedTalmud.Catalog
/-! 36b:5–6. The flag records that the air of the marsh caused the death. The two reports in Rabba’s name differ on this premise. Rava’s report denies that the place mattered. The outcomes differ exactly when the causal premise differs. -/
namespace Talmud.MarshAirOrAngel
open Catalog

def paragraph5 : List String := ["אביי", "משמיה", "דרבה", "אמר", "חייב", "כל", "דיינא", "דלא", "דאין", "כי", "האי", "דינא", "לאו", "דיינא", "הוא", "לא", "מבעיא", "למ\"ד", "תחילתו", "בפשיעה", "וסופו", "באונס", "חייב", "דחייב", "אלא", "אפילו", "למ\"ד", "פטור", "הכא", "חייב", "מ\"ט", "דאמרינן", "הבלא", "דאגמא", "קטלה"]
def paragraph6 : List String := ["רבא", "משמיה", "דרבה", "אמר", "פטור", "כל", "דיינא", "דלא", "דאין", "כי", "האי", "דינא", "לאו", "דיינא", "הוא", "לא", "מיבעיא", "למ\"ד", "תחילתו", "בפשיעה", "וסופו", "באונס", "פטור", "דפטור", "אלא", "אפילו", "למ\"ד", "חייב", "הכא", "פטור", "מאי", "טעמא", "דאמרינן", "מלאך", "המות", "מה", "לי", "הכא", "ומה", "לי", "התם"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (marshAirCaused : Bool) := marshAirCaused

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 35).take 2 = ["רבא", "משמיה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["דרבה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 3 = ["הבלא", "דאגמא", "קטלה"]) ∧
    (liable m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 68).take 8 = ["מלאך", "המות", "מה", "לי", "הכא", "ומה", "לי", "התם"]) ∧
    (liable a ≠ liable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MarshAirOrAngel
