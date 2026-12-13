import VerifiedTalmud.Catalog
/-! SOURCE Pesachim 13a:11–13. Ravin’s five observations are a finite trace. MODELING Infer a cutoff only within the class of single-switch policies. Buyer identity is an additional variable. -/
namespace Talmud.BagDecision
open Catalog

def record : List String := ["שעה", "ראשונה", "אמר", "לו", "המתן", "שניה", "אמר", "לו", "המתן", "שלישית", "אמר", "לו", "המתן", "רביעית", "אמר", "לו", "המתן", "חמישית", "א\"ל", "צא", "ומוכרה", "בשוק"]

def fits (p : Person) (t : Nat) :=
  p = «rabi» ∧ (∀ n : Nat, 1 ≤ n → n ≤ 4 → n < t) ∧ t ≤ 5
theorem infer (n : Nat) : fits «rabi» n ↔ n = 5 := by
  constructor
  · rintro ⟨_,h,u⟩
    have := h 4 (by decide) (by decide)
    omega
  · rintro rfl
    exact ⟨rfl,fun n _ k => by omega,by decide⟩
theorem count : (record.filter (· == "המתן")).length = 4 ∧
    record.drop 17 = ["חמישית","א\"ל","צא","ומוכרה","בשוק"] := by decide
def reading (p : Person) (t : Nat) (israel : Prop) :=
    fits «rabi» t ∧ (p = «rabbi-yehudah-b-ilai» ∧ ¬israel ∨ p = «rabbi-meir» ∧ israel)
theorem compatible (n : Nat) :
    reading «rabbi-yehudah-b-ilai» n False ∧ reading «rabbi-meir» n True ↔ n = 5 := by simp [reading,infer]

end Talmud.BagDecision
