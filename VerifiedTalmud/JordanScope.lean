import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 23a:2-4. Rabbi Ḥananya ben Akavya confines the decree to the Jordan by boat, matching the incident.
MODEL: Restrict to the cited transfer of purification materials. Compare event-level conjunction with features accumulated over separate crossings.
-/
namespace Talmud.JordanScope
open Catalog

def test (v : Person) (jordan boat : Prop) := v=«rabbi-hananyah-b-akabia» ∧ jordan ∧ boat

theorem twoLegs (a b c d : Prop) (h : ¬test «rabbi-hananyah-b-akabia» a b) (k : ¬test «rabbi-hananyah-b-akabia» c d) :
    test «rabbi-hananyah-b-akabia» (a ∨ c) (b ∨ d) ↔ (a ∧ d) ∨ (c ∧ b) := by
  simp [test] at * <;> grind

theorem wrongRiver :
    ¬test «rabbi-hananyah-b-akabia» True False ∧ ¬test «rabbi-hananyah-b-akabia» False True ∧ test «rabbi-hananyah-b-akabia» True True := by
  simp [test]

end Talmud.JordanScope
