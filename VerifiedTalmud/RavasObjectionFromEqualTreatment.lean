import VerifiedTalmud.Catalog
/-! 75b:11–18. Model the third objection to copying the source penalty. Compare the two generations for equality independently of which penalty ranks higher. The local proposal matches the mother’s penalty. Passing this one test does not establish the analogy, which Rava rejects. -/
namespace Talmud.RavasObjectionFromEqualTreatment
open Catalog

def paragraph11 : List String := ["רבא", "אמר", "בין", "למאן", "דאמר", "דון", "מינה", "ומינה", "ובין", "למאן", "דאמר", "דון", "מינה", "ואוקי", "באתרה", "לא", "אתיא"]
def paragraph12 : List String := ["למ\"ד", "דון", "מינה", "ומינה", "מה", "היא", "אם", "אמה", "אסורה", "אף", "הוא", "נמי", "אם", "אמו", "אסורה", "ומינה", "מה", "היא", "בשריפה", "אף", "הוא", "נמי", "בשריפה"]
def paragraph13 : List String := ["למ\"ד", "שריפה", "חמורה", "איכא", "למיפרך", "מה", "להיא", "שכן", "אמה", "בשריפה", "תאמר", "בהוא", "שאמו", "בסקילה"]
def paragraph14 : List String := ["ועוד", "אמו", "בסקילה", "אם", "אמו", "בשריפה"]
def paragraph15 : List String := ["ועוד", "מה", "היא", "לא", "חלקת", "בה", "בין", "אמה", "לאם", "אמה", "אף", "הוא", "נמי", "לא", "תחלוק", "בו", "בין", "אמו", "לאם", "אמו"]
def paragraph16 : List String := ["ולמ\"ד", "סקילה", "חמורה", "מהאי", "קושיא", "לא", "נידונה"]
def paragraph17 : List String := ["ולמ\"ד", "דון", "מינה", "ואוקי", "באתרה", "מה", "היא", "אם", "אמה", "אסורה", "אף", "הוא", "נמי", "אם", "אמו", "אסורה", "ואוקי", "באתרה", "התם", "הוא", "דבשריפה", "אבל", "הכא", "בסקילה", "כדאשכחן", "באמו"]
def paragraph18 : List String := ["למ\"ד", "שריפה", "חמורה", "איכא", "למיפרך"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
inductive Penalty where | burning | stoning deriving DecidableEq
open Penalty
abbrev proposal (localDetails : Bool) := if localDetails then stoning else burning
abbrev uniform (mother grandmother : Penalty) := mother = grandmother

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (harsher : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רבא", "אמר"] ∧
     (words.drop 33).take 7 = ["מה", "היא", "בשריפה", "אף", "הוא", "נמי", "בשריפה"] ∧
     (words.drop 73).take 7 = ["לא", "תחלוק", "בו", "בין", "אמו", "לאם", "אמו"] ∧
     (words.drop 80).take 7 = ["ולמ\"ד", "סקילה", "חמורה", "מהאי", "קושיא", "לא", "נידונה"]) ∧
    ((if harsher then uniform stoning (proposal false) else uniform (proposal false) stoning) ↔ False) := by
  refine ⟨by decide, ?_⟩
  cases harsher <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 103).take 10 = ["ואוקי", "באתרה", "התם", "הוא", "דבשריפה", "אבל", "הכא", "בסקילה", "כדאשכחן", "באמו"]) ∧
    (uniform stoning (proposal l) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RavasObjectionFromEqualTreatment
