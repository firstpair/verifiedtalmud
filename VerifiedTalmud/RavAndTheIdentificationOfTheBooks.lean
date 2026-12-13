import VerifiedTalmud.Catalog
/-! 114b:33–34. The passage moves from naming books to identifying the actual objects. In a model recording title and age, every named title allows two copies of different ages even after the title is fixed. Rav’s reply uses identification of the actual books. In the model it rules out the age substitution that matching titles alone leaves possible, even if the age difference is only one unit. -/
namespace Talmud.RavAndTheIdentificationOfTheBooks
open Catalog

def paragraph33 : List String := ["וליחוש", "דלמא", "זוטרי", "וקא", "טעין", "רברבי", "א\"ר", "יוסי", "בר", "חנינא", "דקאמרי", "ספר", "פלוני", "ופלוני"]
def paragraph34 : List String := ["ודלמא", "הוו", "עתיקי", "וקא", "טעין", "חדתי", "אמר", "רב", "כגון", "דאמרי", "הללו", "כליו", "של", "פלוני", "הללו", "ספריו", "של", "פלוני"]

def words : List String := paragraph33 ++ paragraph34
structure Copy where
 title : Nat
 age : Nat
 deriving DecidableEq

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rav» then decide ((words.drop 20).take 3 = ["אמר", "רב", "כגון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["דקאמרי", "ספר", "פלוני", "ופלוני"] ∧
     (words.drop 14).take 6 = ["ודלמא", "הוו", "עתיקי", "וקא", "טעין", "חדתי"]) ∧
    (∀ t : Nat, ∃ a b : Copy, a.title = t ∧ b.title = t ∧ a.age ≠ b.age) := by
  refine ⟨by decide, ?_⟩
  intro t; exact ⟨⟨t,0⟩, ⟨t,1⟩, rfl,rfl,by simp⟩

theorem consequence (a b : Copy) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 12 = ["אמר", "רב", "כגון", "דאמרי", "הללו", "כליו", "של", "פלוני", "הללו", "ספריו", "של", "פלוני"]) ∧
    (a = b → ¬ (a.title = b.title ∧ a.age < b.age)) := by
  refine ⟨by decide, ?_⟩
  rintro rfl; simp

end Talmud.RavAndTheIdentificationOfTheBooks
