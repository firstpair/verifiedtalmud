import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 74a:4-7. Rabbi Ammi’s betrothal reading separates Rabbi Eliezer, Rabbi Yehoshua and Rabbi Akiva.
MODEL: Assume levirate betrothal with one or two brothers. Test the reported verdict on annulment, with p meaning power to annul.
-/
namespace Talmud.RivalBrotherAnnulment
open Catalog

def test (v : Person) (p : Prop) (b : Nat) := (b=1 ∨ b=2) ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ p ∨ v=«rabbi-yehoshua-b-hananyah» ∧ (p ↔ b=1) ∨ v=«rabbi-akiva» ∧ ¬p)

theorem criterion (b : Nat) :
    test «rabbi-eliezer-b-hyrcanus» True b ∧ test «rabbi-yehoshua-b-hananyah» True b ∧ test «rabbi-akiva» False b ↔ b=1 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

theorem boundary (b : Nat) :
    test «rabbi-eliezer-b-hyrcanus» True b ∧ test «rabbi-yehoshua-b-hananyah» False b ∧ test «rabbi-akiva» False b ↔ b=2 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

end Talmud.RivalBrotherAnnulment
