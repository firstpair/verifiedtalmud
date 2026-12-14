import VerifiedTalmud.Catalog
/-! 101b:3–4. Count the standalone Hebrew word in both questions and their responses together. The first exchange has a third use in the answer about the duty of the day. -/
namespace Talmud.NehemiahReciprocalQuestions
open Catalog

def paragraph3 : List String := ["בשלמא", "לרבנן", "היינו", "דכתיב", "היום", "אלא", "לרבי", "נחמיה", "מאי", "היום", "חובת", "היום"]
def paragraph4 : List String := ["בשלמא", "לרבי", "נחמיה", "היינו", "דכתיב", "הן", "היום", "אלא", "לרבנן", "מאי", "הן", "היום", "ה\"ק", "הן", "הקריבו", "אני", "הקרבתי"]

def words : List String := paragraph3 ++ paragraph4
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 7).take 1 = ["נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "לרבנן", "היינו", "דכתיב", "היום"] ∧
     (words.drop 12).take 7 = ["בשלמא", "לרבי", "נחמיה", "היינו", "דכתיב", "הן", "היום"]) ∧
    (hits.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 10).take 2 = ["חובת", "היום"] ∧
     (words.drop 21).take 3 = ["מאי", "הן", "היום"]) ∧
    ((hits.filter (· < 12)).length = 3 ∧ (hits.filter (· ≥ 12)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NehemiahReciprocalQuestions
