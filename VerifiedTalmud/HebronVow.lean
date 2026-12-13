import VerifiedTalmud.Catalog
/-! Temurah 14b:17–21. DISPUTE: distinguish where Absalom made
his vow, where he might obtain animals, and where he intended to
offer. Model three textual tests and the withdrawal of a fourth
objection. Rav Aha and Rabbah bar Rav Hanan are alternatives. -/
namespace Talmud.HebronVow
open Catalog

inductive Reading | vow | supply | offering deriving DecidableEq

def proposal (via subject : Person) (r : Reading) :=
  subject = «absalom» ∧ (via = «rav-aha» ∨ via = «rabbah-b-rav-chanan») ∧ r = .supply

def fits (subject : Person) (geshur locative free : Bool) (r : Reading) :=
  subject = «absalom» ∧ (geshur=true → r ≠ .vow) ∧
    (locative=true → r ≠ .supply) ∧ (free=false → r ≠ .offering)

theorem reporters (r : Reading) :
    proposal «rav-aha» «absalom» r ↔ proposal «rabbah-b-rav-chanan» «absalom» r := by
  simp [proposal]

theorem objection (p : Person) (r : Reading) (h : proposal p «absalom» r) (g l f : Bool) :
    fits «absalom» g l f r ↔ l=false := by
  rw [h.2.2]
  cases l <;> simp [fits]

theorem joint (r : Reading) :
    fits «absalom» true true true r ↔ r = .offering := by
  cases r <;> simp [fits]

theorem deadEnd (r : Reading) :
    ¬ fits «absalom» true true false r := by
  cases r <;> simp [fits]

theorem force (g l f : Bool) :
    (∀ r, fits «absalom» g l f r ↔ r = .offering) ↔ g=true ∧ l=true ∧ f=true := by
  constructor
  · intro h
    have a := h .vow
    have b := h .supply
    have c := h .offering
    clear h
    cases g <;> cases l <;> cases f <;> simp [fits] at *
  · rintro ⟨rfl,rfl,rfl⟩
    exact joint

theorem alternate (r : Reading) :
    fits «absalom» true false false r ↔ proposal «rav-aha» «absalom» r ∧ proposal «rabbah-b-rav-chanan» «absalom» r := by
  cases r <;> simp [fits,proposal]

end Talmud.HebronVow
