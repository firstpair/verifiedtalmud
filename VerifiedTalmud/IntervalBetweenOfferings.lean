import VerifiedTalmud.Catalog
/-! 7a:2. The question about the second offering, using a strict interval. -/
namespace Talmud.IntervalBetweenOfferings
open Catalog

def words : List String := ["ועוד", "הא", "בעא", "מיניה", "ר'", "ירמיה", "מר'", "זירא", "שעירי", "עצרת", "שקבל", "דמן", "בשני", "כוסות", "ונזרק", "דמו", "של", "ראשון", "שני", "למה", "הוא", "בא", "על", "טומאה", "שאורעה", "בין", "[זריקה", "של]", "זה", "לזה"]

def between (p q : Person) (a b t : Nat) := (p,q) = («rabbi-yirmeyah»,«rav-zera») ∧ a < t ∧ t < b
theorem possible (a b : Nat) : (∃ t, between «rabbi-yirmeyah» «rav-zera» a b t) ↔ a + 1 < b := by
  simp [between]
  constructor
  · rintro ⟨t,h⟩; omega
  · intro h; exact ⟨a+1,by omega,h⟩
theorem uniqueSlot (a t : Nat) : between «rabbi-yirmeyah» «rav-zera» a (a+2) t ↔ t = a+1 := by
  simp [between]; omega
theorem wording : words.drop 25 = ["בין","[זריקה","של]","זה","לזה"] ∧
    ¬ between «rabbi-yirmeyah» «rav-zera» 0 1 1 := by
  exact ⟨by decide,by simp [between]⟩

end Talmud.IntervalBetweenOfferings
