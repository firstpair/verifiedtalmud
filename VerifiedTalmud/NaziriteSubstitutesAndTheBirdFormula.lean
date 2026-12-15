import VerifiedTalmud.Catalog
/-! 2a:1–3. Group the three explicit substitutes together. Use the bird formula as a separate alternative. The dispute concerns an undertaking about birds without an independently effective substitute. -/
namespace Talmud.NaziriteSubstitutesAndTheBirdFormula
open Catalog

def paragraph1 : List String := ["מתני׳", "כל", "כינויי", "נזירות", "כנזירות"]
def paragraph2 : List String := ["האומר", "אהא", "הרי", "זה", "נזיר", "או", "אהא", "נאה", "נזיר", "נזיק", "נזיח", "פזיח", "הרי", "זה", "נזיר", "הריני", "כזה", "הריני", "מסלסל", "הריני", "מכלכל", "הרי", "עלי", "לשלח", "פרע", "הרי", "זה", "נזיר"]
def paragraph3 : List String := ["הרי", "עלי", "ציפורים", "ר\"מ", "אומר", "נזיר", "וחכמים", "אומרים", "אינו", "נזיר:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev vow (substitute birds meir : Bool) := substitute || (birds && meir)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 36).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["כל", "כינויי", "נזירות", "כנזירות"] ∧
     (words.drop 14).take 6 = ["נזיק", "נזיח", "פזיח", "הרי", "זה", "נזיר"]) ∧
    (vow true false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 10 = ["הרי", "עלי", "ציפורים", "ר\"מ", "אומר", "נזיר", "וחכמים", "אומרים", "אינו", "נזיר:"]) ∧
    ((vow s b true ≠ vow s b false) ↔ s = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.NaziriteSubstitutesAndTheBirdFormula
