import VerifiedTalmud.Catalog
/-! 10b:10–11. Posts counts the bed’s posts and height their height in handbreadths. Over four posts the place is unfit at any height; over two posts only when they are ten handbreadths high. As ten handbreadths make a sukka fit, so ten make an upper sukka disqualify the lower one. -/
namespace Talmud.CanopyOverFourPosts
open Catalog

def paragraph10 : List String := ["והא", "לא", "קתני", "הכי", "דתניא", "נקליטין", "שנים", "וקינופות", "ארבעה", "פירס", "על", "גבי", "קינופות", "פסולה", "על", "גבי", "נקליטין", "כשרה", "ובלבד", "שלא", "יהיו", "נקליטין", "גבוהין", "מן", "המטה", "עשרה", "מכלל", "דקינופות", "אף", "על", "פי", "שאין", "גבוהין", "עשרה"]
def paragraph11 : List String := ["שאני", "קינופות", "דקביעי", "והרי", "סוכה", "על", "גבי", "סוכה", "דקביעא", "ואמר", "שמואל", "כהכשרה", "כך", "פסולה", "אמרי", "התם", "דלמפסל", "סוכה", "בעשרה", "הכא", "דלשויי", "אוהלא", "בציר", "מעשרה", "נמי", "הוי", "אוהלא"]

def words : List String := paragraph10 ++ paragraph11
abbrev unfitUnder (posts height : Nat) : Bool := decide (posts = 4 ∨ height ≥ 10)
abbrev upperDisqualifies (height : Nat) : Bool := decide (height ≥ 10)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 43).take 2 = ["ואמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 5 = ["פירס", "על", "גבי", "קינופות", "פסולה"]) ∧
    (unfitUnder 4 3 = true ∧ unfitUnder 2 3 = false ∧ unfitUnder 2 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 5 = ["ואמר", "שמואל", "כהכשרה", "כך", "פסולה"]) ∧
    (upperDisqualifies 10 = true ∧ upperDisqualifies 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CanopyOverFourPosts
