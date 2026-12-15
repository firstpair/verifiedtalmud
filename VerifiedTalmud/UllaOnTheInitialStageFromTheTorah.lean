import VerifiedTalmud.Catalog
/-! 54a:11–13. From the menstruating woman alone it can be refuted, since she renders her partner impure, so it is learned from a brother’s wife, called niddah by the verse. The flags mark the two sources. Ulla; anyone the model marks as the source is he. -/
namespace Talmud.UllaOnTheInitialStageFromTheTorah
open Catalog

def paragraph11 : List String := ["אחד", "המערה:", "אמר", "עולא", "מנין", "להעראה", "מן", "התורה", "שנאמר", "(ויקרא", "כ,", "יח)", "ואיש", "אשר", "ישכב", "את", "אשה", "דוה", "וגלה", "את", "ערותה", "את", "מקורה", "הערה", "מכאן", "להעראה", "מן", "התורה"]
def paragraph12 : List String := ["אשכחן", "נדה", "שאר", "עריות", "מנין", "וכ\"ת", "נילף", "מנדה", "מה", "לנדה", "שכן", "מטמאה", "את", "בועלה"]
def paragraph13 : List String := ["אלא", "אתיא", "מאשת", "אח", "דכתיב", "(ויקרא", "כ,", "כא)", "ואיש", "אשר", "יקח", "את", "אשת", "אחיו", "נדה", "היא", "וכי", "אשת", "אחיו", "[לעולם]", "נדה", "היא", "אלא", "כנדה", "מה", "נדה", "בהעראה", "אף", "אשת", "אח", "בהעראה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev initialCounts (niddah brothersWife : Bool) : Bool := niddah || brothersWife
abbrev source (p : Person) : Bool := decide (p = «ulla»)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (n b : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 42).take 4 = ["אלא", "אתיא", "מאשת", "אח"]) ∧
    (initialCounts true b = true ∧ initialCounts n true = true ∧ initialCounts false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 4 = ["אמר", "עולא", "מנין", "להעראה"]) ∧
    (∀ p : Person, source p = true → p = «ulla») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.UllaOnTheInitialStageFromTheTorah
