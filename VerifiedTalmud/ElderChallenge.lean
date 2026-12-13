import VerifiedTalmud.Catalog

namespace Talmud.ElderChallenge
open Catalog
set_option autoImplicit false

def standard (p : Person) (e j b : Prop) := p=«rebbi-hiyya-b-rebbi-isaac-from-atoshia» ∧ ((e ∧ b → j))

theorem precedent (e j : Prop) : ¬standard «rebbi-hiyya-b-rebbi-isaac-from-atoshia» e j True ↔ e ∧ ¬j := by
  unfold standard at *
  grind

theorem reply (e j b : Prop) (h : standard «rebbi-hiyya-b-rebbi-isaac-from-atoshia» e j b) (x : e) (y : ¬j) : ¬b ∧ ¬standard «rebbi-hiyya-b-rebbi-isaac-from-atoshia» e j True := by
  unfold standard at *
  grind

def precedentRule (p : Person) (s b : Prop) := p=«rebbi-eleazar-b-hannad» ∧ (s ∧ b)

theorem test (s b : Prop) (x : precedentRule «rebbi-eleazar-b-hannad» s b) : ¬(s → ¬b) ∧ ¬(b → ¬s) := by
  unfold precedentRule at *
  grind

theorem reinstatement (s b : Prop) (x : precedentRule «rebbi-eleazar-b-hannad» s b) (r : Prop) : (b ∧ ¬r ↔ ¬r) ∧ (r → ¬(b ∧ ¬r)) := by
  unfold precedentRule at *
  grind

end Talmud.ElderChallenge
