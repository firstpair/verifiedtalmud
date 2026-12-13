import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:4:5. The colleagues report the rule from the lips inward in Rabbi Abba bar Zavda’s name. A dental counterexample motivates the alternate cavity reading.
MODEL: Model consistency with an independent prohibition as exclusion of its case from a sufficient condition. Keep other possible exceptions open.
-/
namespace Talmud.DentalCounterinstance
open Catalog

def test (v : Person) (revised lips cavity barred : Prop) := v=«rebbi-abba-b-zavida» ∧ (((¬revised ∧ lips) ∨ (revised ∧ cavity)) → ¬barred)

theorem criterion (l c b : Prop) :
    test «rebbi-abba-b-zavida» True l c b ∧ ¬test «rebbi-abba-b-zavida» False l c b ↔ l ∧ ¬c ∧ b := by
  simp [test] at * <;> grind

theorem boundary (l c : Prop) :
    (∀ b : Prop, test «rebbi-abba-b-zavida» False l c b → test «rebbi-abba-b-zavida» True l c b) ↔ (c → l) := by
  constructor
  · intro h
    have k := h True
    simp [test] at k <;> grind
  · intro h b
    simp [test] <;> grind

end Talmud.DentalCounterinstance
