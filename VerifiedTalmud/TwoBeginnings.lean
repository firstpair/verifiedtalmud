import VerifiedTalmud.Catalog

namespace Talmud.TwoBeginnings
open Catalog
set_option autoImplicit false

def reassurance (p : Person) (k g : Prop) := (p=«jehoiakim» ∧ ¬k ∧ g) ∨ (p=«zedekiah» ∧ k ∧ ¬g)

theorem invert (k g : Prop) (h : reassurance «jehoiakim» k g ∨ reassurance «zedekiah» k g) : (k ↔ ¬g) ∧ (g ↔ reassurance «jehoiakim» k g) := by
  have distinct : «jehoiakim» ≠ «zedekiah» := by decide
  unfold reassurance at *
  grind

theorem attribution (k g : Prop) (h : reassurance «zedekiah» k g) : ¬reassurance «jehoiakim» k g ∧ reassurance «jehoiakim» g k := by
  have distinct : «jehoiakim» ≠ «zedekiah» := by decide
  unfold reassurance at *
  grind

end Talmud.TwoBeginnings
