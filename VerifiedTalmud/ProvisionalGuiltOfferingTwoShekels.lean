import VerifiedTalmud.Catalog
/-! 48a:15–16. The juxtaposition teaches that a provisional guilt offering, like the certain one, is a ram worth at least two silver shekels, lest the doubt be stricter than the certainty. Rabbi Akiva derives one law for all guilt offerings from that verse; anyone the model marks as so deriving is he. -/
namespace Talmud.ProvisionalGuiltOfferingTwoShekels
open Catalog

def paragraph15 : List String := ["לאשם", "בכסף", "שקלים", "שלא", "תאמר", "לא", "יהא", "ספיקו", "חמור", "מודאו", "מה", "ודאו", "חטאת", "בת", "דנקא", "אף", "ספיקו", "אשם", "בר", "דנקא"]
def paragraph16 : List String := ["ורבי", "עקיבא", "הא", "סברא", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "ז,", "א)", "מזאת", "תורת", "האשם", "תורה", "אחת", "לכל", "האשמות"]

def words : List String := paragraph15 ++ paragraph16
abbrev minShekels (certain : Bool) : Nat := 2
abbrev derives (p : Person) : Bool := decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 5 = ["אף", "ספיקו", "אשם", "בר", "דנקא"]) ∧
    (minShekels false = 2 ∧ minShekels false = minShekels true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 6 = ["ורבי", "עקיבא", "הא", "סברא", "מנא", "ליה"]) ∧
    (∀ p : Person, derives p = true → p = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ProvisionalGuiltOfferingTwoShekels
