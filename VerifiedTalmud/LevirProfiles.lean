import VerifiedTalmud.Catalog
/-! 10:5:1. Compare the stated authority to annul a vow for a woman awaiting levirate marriage. Domain restricted to one or two brothers. No assertion about the later questions on other relationships. -/
namespace Talmud.LevirProfiles
open Catalog

def allows (p : Person) (brothers : Nat) :=
  p = «rabbi-eliezer-b-hyrcanus» ∨ (p = «rabbi-yehoshua-b-hananyah» ∧ brothers = 1)
def panel (p : Person) := p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehoshua-b-hananyah» ∨ p = «rabbi-akiva»
theorem split (p : Person) : allows p 1 ∧ ¬allows p 2 ↔ p = «rabbi-yehoshua-b-hananyah» := by
  simp [allows]; have : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  grind
theorem monotone (p : Person) (h : allows p 2) : allows p 1 := by
  simp [allows] at *; exact .inl h
theorem identify (p q : Person) (hp : panel p) (hq : panel q)
    (one : allows p 1 ↔ allows q 1) (two : allows p 2 ↔ allows q 2) : p = q := by
  have a : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have b : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  have c : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  simp [allows,panel] at *; grind
theorem middle : allows «rabbi-yehoshua-b-hananyah» 1 ∧ ¬allows «rabbi-yehoshua-b-hananyah» 2 ∧ allows «rabbi-eliezer-b-hyrcanus» 2 ∧ ¬allows «rabbi-akiva» 1 := by
  unfold allows; decide

end Talmud.LevirProfiles
