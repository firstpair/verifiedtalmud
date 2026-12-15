import VerifiedTalmud.Catalog
/-! 48a:3–4. None means no liability for the person under consideration. Compare the two possible subjects of the baraita. Retain the alternative about the owner of the goring ox as a proposed reading subject to the ensuing question. -/
namespace Talmud.TwoCandidatesForCourtyardLiability
open Catalog

def paragraph3 : List String := ["ת\"ש", "הכניס", "שורו", "לחצר", "בעל", "הבית", "שלא", "ברשות", "ובא", "שור", "ממקום", "אחר", "ונגחו", "פטור", "ואם", "הכניס", "ברשות", "חייב", "מאן", "פטור", "ומאן", "חייב", "לאו", "פטור", "בעל", "חצר", "וחייב", "בעל", "חצר"]
def paragraph4 : List String := ["לא", "פטור", "בעל", "השור", "וחייב", "בעל", "השור", "אי", "הכי", "מאי", "ברשות", "ומאי", "שלא", "ברשות", "איכא"]

def words : List String := paragraph3 ++ paragraph4
inductive Owner where | yard | ox deriving DecidableEq
abbrev allocation (yardReading allowed : Bool) : Option Owner := if allowed then some (if yardReading then .yard else .ox) else none

theorem textualCase (y : Bool) :
    ((words.drop 6).take 12 = ["שלא", "ברשות", "ובא", "שור", "ממקום", "אחר", "ונגחו", "פטור", "ואם", "הכניס", "ברשות", "חייב"]) ∧
    (allocation y true ≠ allocation y false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (p : Bool) :
    ((words.drop 22).take 7 = ["לאו", "פטור", "בעל", "חצר", "וחייב", "בעל", "חצר"] ∧
     (words.drop 29).take 7 = ["לא", "פטור", "בעל", "השור", "וחייב", "בעל", "השור"]) ∧
    (allocation true p ≠ allocation false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoCandidatesForCourtyardLiability
