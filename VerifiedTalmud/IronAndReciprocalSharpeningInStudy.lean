import VerifiedTalmud.Catalog
/-! 7a:8. Follow the aligned attribution to Hama son of Hanina while preserving the parenthetical Hebrew. Distinguish two participants in the analogy. Represent the mutual development in halakha by both directions on the same pair. -/
namespace Talmud.IronAndReciprocalSharpeningInStudy
open Catalog

def words : List String := ["אמר", "רבי", "חמא", "(אמר", "רבי)", "חנינא", "מאי", "דכתיב", "(משלי", "כז,", "יז)", "ברזל", "בברזל", "יחד", "לומר", "לך", "מה", "ברזל", "זה", "אחד", "מחדד", "את", "חבירו", "אף", "שני", "תלמידי", "חכמים", "מחדדין", "זה", "את", "זה", "בהלכה"]

abbrev expositor := «rabbi-hama-b-r-hanina»
inductive Student where | first | second deriving DecidableEq
abbrev sharpens := [(Student.first,Student.second),(.second,.first)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 5 = ["רבי", "חמא", "(אמר", "רבי)", "חנינא"]) else
  false

theorem textualCase (a b : Student) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבי", "חמא", "(אמר", "רבי)", "חנינא"] ∧
     (words.drop 11).take 3 = ["ברזל", "בברזל", "יחד"] ∧
     (words.drop 19).take 4 = ["אחד", "מחדד", "את", "חבירו"]) ∧
    (expositor = «rabbi-hama-b-r-hanina» ∧ ((a,b) ∈ sharpens ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Student) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 23).take 9 = ["אף", "שני", "תלמידי", "חכמים", "מחדדין", "זה", "את", "זה", "בהלכה"]) ∧
    ((a,b) ∈ sharpens ↔ (b,a) ∈ sharpens) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IronAndReciprocalSharpeningInStudy
