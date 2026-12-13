import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Makkot 3:4:1. Judah's conclusion and the Sages' rule about an attached positive command, in the mother bird example.
MODEL: Test how a proposed qualifying obligation relates to the conclusions, without attributing the Sages' premise to Judah.
-/
namespace Talmud.CorrectiveObligation
open Catalog

def reading (v : Person) (liable send : Prop) :=
  if v = «rabbi-yehudah-b-ilai» then liable ∧ ¬ send else ¬ liable ∧ send

theorem incompatibility (l s q : Prop) (h : reading «rabbi-yehudah-b-ilai» l s)
    (exclusion : q → ¬ l) : ¬ q := by
  simp [reading] at h
  exact fun a => exclusion a h.1

theorem noConverse :
    ¬ ∀ l s : Prop, (s → ¬ l) → (¬ reading «rabbi-yehudah-b-ilai» l s → s) := by
  intro h
  exact h False False (by simp) (by simp [reading])

end Talmud.CorrectiveObligation
