import VerifiedTalmud.Catalog
/-! 45a:1–2. Distinguish the threshold of the reported rule from its practical explanation. -/
namespace Talmud.DeclarationWitnesses
open Catalog

def explanation : List String := ["ור'", "יהושע", "בן", "לוי", "אמר", "דבר", "תורה", "אפילו", "באחד", "הוי", "הפקר", "ומה", "טעם", "אמרו", "בשלשה", "כדי", "שיהא", "אחד", "זוכה", "ושנים", "מעידין:"]

def sufficient (p : Person) (n : Nat) :=
  (p = «rabbi-yochanan-b-napacha» ∧ 3 ≤ n) ∨ (p = «rabbi-yehoshua-b-levi» ∧ 1 ≤ n)
def roles (n : Nat) := ∃ acquirers witnesses : Nat,
  acquirers + witnesses ≤ n ∧ 1 ≤ acquirers ∧ 2 ≤ witnesses
theorem difference (n : Nat) :
    sufficient «rabbi-yehoshua-b-levi» n ∧ ¬ sufficient «rabbi-yochanan-b-napacha» n ↔ n = 1 ∨ n = 2 := by
  have a : «rabbi-yehoshua-b-levi» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [sufficient,a,Ne.symm a]
  omega
theorem minimum (n : Nat) : roles n ↔ sufficient «rabbi-yochanan-b-napacha» n := by
  have a : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  simp [sufficient,a]
  constructor
  · rintro ⟨x,y,h⟩; omega
  · intro h; exact ⟨1,2,h,by decide,by decide⟩
theorem tight (a w : Nat) (h : a+w ≤ 3) (ha : 1 ≤ a) (hw : 2 ≤ w) :
    a = 1 ∧ w = 2 ∧ explanation.drop 17 = ["אחד","זוכה","ושנים","מעידין:"] := by
  exact ⟨by omega,by omega,by decide⟩

end Talmud.DeclarationWitnesses
