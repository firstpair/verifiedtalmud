import VerifiedTalmud.Catalog
/-! SOURCE Bava Batra 73a:6–7 in Hebrew. The English combines earlier material and places Rava’s explanation in paragraph 6. MODELING Compare the two names under his interpretation of the sale. -/
namespace Talmud.BoatDialects
open Catalog

def natanWords : List String := ["המוכר", "את", "הספינה", "מכר", "את", "הביצית"]
def sumWords : List String := ["המוכר", "את", "הספינה", "מכר", "את", "הדוגית"]

def term (p : Person) (w : String) := p = «rabbi-natan-habavli» ∧ w = "הביצית" ∨ p = «sumkhos» ∧ w = "הדוגית"
def reading (p : Person) (meaning : String → Nat) :=
  p = «rava» ∧ meaning "הביצית" = meaning "הדוגית"
theorem substitutable (f : String → Nat) (h : reading «rava» f) (x y : String)
    (a : term «rabbi-natan-habavli» x) (b : term «sumkhos» y) (included : Nat → Prop) :
    included (f x) ↔ included (f y) := by
  simp [term,show «rabbi-natan-habavli» ≠ «sumkhos» by decide,show «sumkhos» ≠ «rabbi-natan-habavli» by decide] at a b
  rw [a,b,h.2]
theorem force (f : String → Nat) :
    reading «rava» f ↔ ∀ test : Nat → Prop, test (f "הביצית") ↔ test (f "הדוגית") := by
  constructor
  · intro h test
    rw [h.2]
  · intro h
    exact ⟨rfl,(h (fun n => f "הביצית" = n)).mp rfl⟩
theorem parallel : natanWords.take 5 = sumWords.take 5 ∧
    natanWords.getLast? ≠ sumWords.getLast? ∧ natanWords.length = 6 ∧ sumWords.length = 6 := by decide

end Talmud.BoatDialects
