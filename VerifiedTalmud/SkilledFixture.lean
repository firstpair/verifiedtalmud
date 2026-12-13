import VerifiedTalmud.Catalog

namespace Talmud.SkilledFixture
open Catalog
set_option autoImplicit false

def assigns (p : Person) (e m l : Prop) := p=«rebbi-isaac-b-haqula» ∧ (m → e) ∧ (l ↔ e)

theorem infer (e m l : Prop) (a : assigns «rebbi-isaac-b-haqula» e m l) (h : m) : l ∧ ¬assigns «rebbi-isaac-b-haqula» e m (¬l) := by
  unfold assigns at *
  grind

theorem limit (e m l : Prop) (a : assigns «rebbi-isaac-b-haqula» e m l) : (assigns «rebbi-isaac-b-haqula» e (¬m) l ↔ l) := by
  unfold assigns at *
  grind

end Talmud.SkilledFixture
