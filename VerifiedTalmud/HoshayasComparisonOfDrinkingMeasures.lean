import VerifiedTalmud.Catalog
/-! 80a:16. Use the aligned explanation of the objection. Represent a cheekful and a quarter log in a common unit. Assume the cheekful assigned to Beit Hillel is smaller. Give a witness to the objection without anticipating its answer. -/
namespace Talmud.HoshayasComparisonOfDrinkingMeasures
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "הושעיא", "אם", "כן", "הוה", "ליה", "מקולי", "ב\"ש", "ומחומרי", "ב\"ה", "אמר", "ליה"]

abbrev reaches (amount threshold : Nat) := threshold ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase (n cheek quarter : Nat) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 6 = ["מתקיף", "לה", "רב", "הושעיא", "אם", "כן"]) ∧
    ((reaches n cheek ∧ ¬ reaches n quarter) ↔ cheek ≤ n ∧ n < quarter) := by
  refine ⟨by decide, ?_⟩
  unfold reaches; omega

theorem consequence (cheek quarter : Nat) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 6).take 6 = ["הוה", "ליה", "מקולי", "ב\"ש", "ומחומרי", "ב\"ה"]) ∧
    (cheek < quarter → reaches cheek cheek ∧ ¬ reaches cheek quarter) := by
  refine ⟨by decide, ?_⟩
  unfold reaches; omega

end Talmud.HoshayasComparisonOfDrinkingMeasures
