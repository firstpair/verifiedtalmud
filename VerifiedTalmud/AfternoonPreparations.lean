import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:4:4. Rav prohibits the preparation when Yom Kippur coincides with Shabbat. Rabbi Elazar allows it from the afternoon service onward.
MODEL: Compare the weekday background rule with the disputed coincident fast, in the afternoon window before nightfall. A task may finish at nightfall. No practical advice is inferred.
-/
namespace Talmud.AfternoonPreparations
open Catalog

def test (v : Person) (sabbath : Prop) (minha night start duration : Nat) := (v=«rabbi-elazar-b-pedat» ∨ v=«rav» ∧ ¬sabbath) ∧ minha≤start ∧ 0<duration ∧ start+duration≤night

theorem criterion (b : Prop) (m n s d : Nat) :
    test «rabbi-elazar-b-pedat» b m n s d ∧ ¬test «rav» b m n s d ↔ b ∧ 0<d ∧ m≤s ∧ s≤n-d ∧ d≤n := by
  simp [test,«rav»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (m n d : Nat) :
    (∃ s, test «rabbi-elazar-b-pedat» True m n s d ∧ test «rav» False m n s d) ↔ 0<d ∧ d≤n-m := by
  constructor
  · rintro ⟨s,h,_⟩
    simp [test,«rav»,«rabbi-elazar-b-pedat»] at h <;> omega
  · intro h
    exact ⟨m,by simp [test,«rav»,«rabbi-elazar-b-pedat»] <;> omega⟩

end Talmud.AfternoonPreparations
