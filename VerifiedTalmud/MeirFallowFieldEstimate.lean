import VerifiedTalmud.Catalog
/-! 104a:7–8. Take a uniform estimate of the owner’s entitlement per plot. The contractual estimate is additive over disjoint groups of plots. Under a fixed positive estimate per plot, equal compensation determines the same number of unworked plots. -/
namespace Talmud.MeirFallowFieldEstimate
open Catalog

def paragraph7 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "והובירה", "שמין", "אותה", "כמה", "ראויה", "לעשות", "ונותן", "לו", "שכך", "כותב", "לו", "אם", "אוביר", "ולא", "אעביד", "אשלם", "במיטבא:"]
def paragraph8 : List String := ["גמ׳", "ר\"מ", "היה", "דורש", "לשון", "הדיוט", "דתניא", "ר\"מ", "אומר", "אם", "אוביר", "ולא", "אעביד", "אשלם", "במיטבא"]

def words : List String := paragraph7 ++ paragraph8
def shareValue (yieldPerPlot plots : Nat) := yieldPerPlot * plots

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (y a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 5 = ["שמין", "אותה", "כמה", "ראויה", "לעשות"] ∧
     (words.drop 22).take 5 = ["ר\"מ", "היה", "דורש", "לשון", "הדיוט"]) ∧
    (shareValue y (a+b) = shareValue y a + shareValue y b) := by
  refine ⟨by decide, ?_⟩
  exact Nat.mul_add y a b

theorem consequence (y a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 6 = ["אם", "אוביר", "ולא", "אעביד", "אשלם", "במיטבא"]) ∧
    (0 < y → shareValue y a = shareValue y b → a = b) := by
  refine ⟨by decide, ?_⟩
  intro h e
  exact Nat.eq_of_mul_eq_mul_left h e

end Talmud.MeirFallowFieldEstimate
