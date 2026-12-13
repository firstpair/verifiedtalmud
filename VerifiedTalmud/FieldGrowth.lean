import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:3:3. A field a third ripe before purchase. Akiva exempts
the increment. The Sages count that increment.
MODEL: represent additional growth in whole units, leaving negative
changes outside scope. Immediate harvest has zero increment.
-/
namespace Talmud.FieldGrowth
open Catalog

def base (view : Option Person) (growth amount : Nat) :=
  (view = some «rabbi-akiva» ∧ amount = 0) ∨ (view = none ∧ amount = growth)

theorem common (g : Nat) :
    (∃ b, base (some «rabbi-akiva») g b ∧ base none g b) ↔ g = 0 := by
  simp [base]
  omega

theorem pooled (g h : Nat) :
    (∃ a b, base (some «rabbi-akiva») g a ∧ base (some «rabbi-akiva») h b ∧
      base none (g+h) (a+b)) ↔ g = 0 ∧ h = 0 := by
  simp [base]
  omega

theorem noConverse :
    ∃ growth : Nat → Nat, growth 0 = 0 ∧ growth 2 > 0 ∧
      ∃ amount, base (some «rabbi-akiva») (growth 1) amount ∧
        base none (growth 1) amount := by
  exact ⟨fun n => n-1,rfl,by decide,(common _).mpr rfl⟩

end Talmud.FieldGrowth
