import VerifiedTalmud.Catalog
/-! 5b:9–10. For an eight-cubit total and whole-cubit parts, exactly four standing cubits escape both strict inequalities. Outside the equal case exactly one strict comparison holds. The treatment of doubt is supplied separately by the text. -/
namespace Talmud.AshiEightCubitAlternatives
open Catalog

def paragraph9 : List String := ["רב", "אשי", "אמר", "אפילו", "תימא", "במבוי", "שמונה", "נמי", "לא", "צריך", "לחי", "מה", "נפשך", "אי", "עומד", "נפיש", "ניתר", "בעומד", "מרובה", "על", "הפרוץ", "ואי", "פרוץ", "נפיש", "נידון", "משום", "לחי"]
def paragraph10 : List String := ["מאי", "אמרת", "דשוו", "תרוייהו", "כי", "הדדי", "הוה", "ליה", "ספק", "דבריהן", "וספק", "דבריהן", "להקל:"]

def words : List String := paragraph9 ++ paragraph10
def standingWins (s : Nat) := 8-s < s
def openingWins (s : Nat) := s < 8-s

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["רב", "אשי", "אמר", "אפילו", "תימא", "במבוי", "שמונה"] ∧
     (words.drop 13).take 3 = ["אי", "עומד", "נפיש"] ∧
     (words.drop 21).take 3 = ["ואי", "פרוץ", "נפיש"]) ∧
    (s ≤ 8 → (¬ standingWins s ∧ ¬ openingWins s ↔ s = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold standingWins openingWins
  omega

theorem consequence (s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["דשוו", "תרוייהו", "כי", "הדדי"] ∧
     (words.drop 37).take 3 = ["וספק", "דבריהן", "להקל:"]) ∧
    (s ≤ 8 → s ≠ 4 → (standingWins s ↔ ¬ openingWins s)) := by
  refine ⟨by decide, ?_⟩
  unfold standingWins openingWins
  omega

end Talmud.AshiEightCubitAlternatives
