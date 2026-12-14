import VerifiedTalmud.Catalog
/-! 8b:11–12. Each flag records whether one of the two disputants says a koy is like excrement. The paragraph gives two versions of who the first disputant is. The first flag marks earth brought in to cover excrement. The second marks using it for excrement as against a bird’s blood. -/
namespace Talmud.KoyAndCoveringEarth
open Catalog

def paragraph11 : List String := ["אמרי", "במערבא", "פליגי", "בה", "ר'", "יוסי", "בר", "חמא", "ור'", "זירא", "ואמרי", "לה", "רבא", "בריה", "דרב", "יוסף", "בר", "חמא", "ור'", "זירא", "חד", "אמר", "כוי", "הרי", "הוא", "כצואה", "וחד", "אמר", "כוי", "אינו", "כצואה"]
def paragraph12 : List String := ["תסתיים", "דרבא", "הוא", "דאמר", "כוי", "הרי", "הוא", "כצואה", "דאמר", "רבא", "הכניס", "עפר", "לכסות", "בו", "צואה", "מותר", "לכסות", "בו", "דם", "צפור", "דם", "צפור", "אסור", "לכסות", "בו", "צואה", "תסתיים"]

def words : List String := paragraph11 ++ paragraph12
abbrev fits (a b : Bool) := a != b
abbrev mayCover (broughtForExcrement coverExcrement : Bool) := broughtForExcrement || !coverExcrement

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 3 = ["דאמר", "רבא", "הכניס"]) else
  if p = «rav-zera» then decide ((words.drop 19).take 2 = ["זירא", "חד"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 20).take 11 = ["חד", "אמר", "כוי", "הרי", "הוא", "כצואה", "וחד", "אמר", "כוי", "אינו", "כצואה"]) ∧
    (fits a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 41).take 10 = ["הכניס", "עפר", "לכסות", "בו", "צואה", "מותר", "לכסות", "בו", "דם", "צפור"]) ∧
    (mayCover true c = true ∧ (mayCover false c = true ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KoyAndCoveringEarth
