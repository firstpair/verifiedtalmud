import VerifiedTalmud.Catalog
/-! 17a:4. ORDER The question places Jonah after both kings historically. Compare this with the order of the sixth and seventh invocations. -/
namespace Talmud.ClosingBlessings
open Catalog

def orderText : List String := ["על", "הששית", "הוא", "אומר", "מי", "שענה", "את", "יונה", "כו'", "על", "השביעית", "הוא", "אומר", "מי", "שענה", "את", "דוד", "כו':", "מכדי", "יונה", "בתר", "דוד", "ושלמה", "הוה"]

def slot (p : Person) := if p = «jonah» then 6 else if p = «king-david» ∨ p = «king-solomon» then 7 else 0

theorem invert (date : Person → Nat) (d : date «king-david» < date «jonah»)
    (s : date «king-solomon» < date «jonah») (k : Person) (h : k = «king-david» ∨ k = «king-solomon») :
    date k < date «jonah» ∧ slot «jonah» < slot k := by
  rcases h with rfl|rfl
  · exact ⟨d,by decide⟩
  · exact ⟨s,by decide⟩

theorem impossible (date : Person → Nat) (h : date «king-david» < date «jonah») :
    ¬∀ x y, slot x < slot y → date x ≤ date y := by
  intro order
  have k := order «jonah» «king-david» (by decide)
  omega

theorem forced (n m : Nat) (slots : (n = 6 ∧ m = 7) ∨ (n = 7 ∧ m = 6))
    (lastKing : m = slot «king-david») : n = slot «jonah» ∧ m = slot «king-solomon» := by
  have a : slot «king-david» = 7 := by decide
  have b : slot «king-solomon» = 7 := by decide
  have c : slot «jonah» = 6 := by decide
  omega

end Talmud.ClosingBlessings
