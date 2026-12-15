import VerifiedTalmud.Catalog
/-! 19a:22–23. Start with four kinds. In the first proposed explanation the school need not retain that limit. Model the second answer by counting altered appearances under their existing kinds. The number reclassified cannot exceed the extras. -/
namespace Talmud.CountingKindsRatherThanChangedAppearances
open Catalog

def paragraph22 : List String := ["בש\"א", "אף", "כמימי", "תלתן", "ולית", "להו", "לב\"ש", "דמיה", "דמיה", "הרי", "כאן", "ארבעה"]
def paragraph23 : List String := ["אב\"א", "לית", "להו", "ואב\"א", "אית", "להו", "מי", "לא", "א\"ר", "חנינא", "שחור", "אדום", "הוא", "אלא", "שלקה", "ה\"נ", "מלקא", "הוא", "דלקי"]

def words : List String := paragraph22 ++ paragraph23
abbrev kinds (extra derived : Nat) := 4 + (extra - derived)

theorem textualCase (n : Nat) :
    ((words.drop 7).take 5 = ["דמיה", "דמיה", "הרי", "כאן", "ארבעה"] ∧
     (words.drop 12).take 3 = ["אב\"א", "לית", "להו"]) ∧
    (0 < n → 4 < kinds n 0) := by
  refine ⟨by decide, ?_⟩
  unfold kinds; omega

theorem consequence (n d : Nat) :
    ((words.drop 22).take 9 = ["שחור", "אדום", "הוא", "אלא", "שלקה", "ה\"נ", "מלקא", "הוא", "דלקי"]) ∧
    (d ≤ n → (kinds n d = 4 ↔ d = n)) := by
  refine ⟨by decide, ?_⟩
  unfold kinds; omega

end Talmud.CountingKindsRatherThanChangedAppearances
