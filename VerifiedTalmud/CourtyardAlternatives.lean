import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 3:7:2. Eleazar on chickens in another’s courtyard. Yose distinguishes permission from evidence of possession.
MODEL: Condition on the observed use. If unauthorized it grounds the claim. No converse assumed.
-/
namespace Talmud.CourtyardAlternatives
open Catalog

def account (v : Person) (permission evidence : Prop) :=
  v=«rabbi-elazar-b-pedat» ∧ (¬permission → evidence)

theorem uncertainty (e : Prop) :
    (∀ p, account «rabbi-elazar-b-pedat» p e) ↔ e := by
  constructor
  · intro h; exact (h False).2 id
  · intro h p; exact ⟨rfl, fun _ => h⟩

theorem insufficient (p : Prop) :
    (∃ e, account «rabbi-elazar-b-pedat» p e ∧ ¬e) ↔ p := by
  constructor
  · rintro ⟨e,⟨_,a⟩,b⟩
    exact Classical.byContradiction (fun n => b (a n))
  · intro h; exact ⟨False,⟨rfl,fun n => n h⟩,id⟩

end Talmud.CourtyardAlternatives
