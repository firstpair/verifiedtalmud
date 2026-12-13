import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 5:5:2. Hiyya bar Ashi reports Rav's crackling coals exception. Nahum bar Simai is cited with a qualification.
MODEL: Read the qualification as requiring a leaping flame for that exception. Contrast the wording with and without this restriction.
-/
namespace Talmud.CoalBenediction
open Catalog

def bless (v : Person) (crackle leap : Prop) :=
  crackle ∧ (v = «nahum-b-rebbi-simai» → leap)

theorem exposure (c l : Prop) :
    (bless «rav-chiya-b-ashi» c l ∧ ¬ bless «nahum-b-rebbi-simai» c l) ↔ c ∧ ¬ l := by
  simp [bless, «rav-chiya-b-ashi», «nahum-b-rebbi-simai»]
  grind

theorem necessity (v : Person) :
    (∀ c l, bless v c l → l) ↔ v = «nahum-b-rebbi-simai» := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h True False ⟨trivial, fun he => False.elim (hn he)⟩
  · rintro rfl c l h; exact h.2 rfl

end Talmud.CoalBenediction
