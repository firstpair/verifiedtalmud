import VerifiedTalmud.Catalog
/-! 54b:1. Count occasions of finding fruit, regardless of the number of figs. The teaching introduced on 54a describes successive ripening. Count each occasion of discovering meaning as one success under the analogy. Earlier discoveries do not diminish the gain from another series of visits. -/
namespace Talmud.FreshFigsOnAnotherVisit
open Catalog

def words : List String := ["כל", "זמן", "שאדם", "ממשמש", "בה", "מוצא", "בה", "תאנים", "אף", "דברי", "תורה", "כל", "זמן", "שאדם", "הוגה", "בהן", "מוצא", "בהן", "טעם"]

abbrev finds593 (prior visits : Nat) := prior + visits

theorem textualCase (p n : Nat) :
    ((words.drop 0).take 8 = ["כל", "זמן", "שאדם", "ממשמש", "בה", "מוצא", "בה", "תאנים"]) ∧
    (finds593 p (n+1) = finds593 p n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold finds593
  omega

theorem consequence (p q n : Nat) :
    ((words.drop 8).take 11 = ["אף", "דברי", "תורה", "כל", "זמן", "שאדם", "הוגה", "בהן", "מוצא", "בהן", "טעם"]) ∧
    (finds593 p n - p = finds593 q n - q) := by
  refine ⟨by decide, ?_⟩
  unfold finds593
  omega

end Talmud.FreshFigsOnAnotherVisit
