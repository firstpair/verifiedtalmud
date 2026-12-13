import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 53a:7. Rabbi Yohanan is reported to transpose the last two seasonal dates.
MODEL: Let h and p mark Hanukkah and Purim in increasing order and t a day. Compare exclusive ordinary deadlines for figs and dates before any extension on later produce. A flag selects the transposition and f selects figs.
-/
namespace Talmud.DateAndFigTransposition
open Catalog

def test (v : Person) (r f : Prop) (h p t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (h<p ∧ ((r ↔ f) ∧ t<p ∨ ¬(r ↔ f) ∧ t<h))

theorem criterion (h p t : Nat) (q : h<p) :
    test «rabbi-yochanan-b-napacha» True True h p t ∧ ¬test «rabbi-yochanan-b-napacha» False True h p t ↔ h≤t ∧ t<p := by
  simp [test] at * <;> grind

theorem boundary (h p t : Nat) (r : Prop) :
    (test «rabbi-yochanan-b-napacha» r True h p t ∨ test «rabbi-yochanan-b-napacha» r False h p t) ↔ h<p ∧ t<p := by
  simp [test] at * <;> grind

end Talmud.DateAndFigTransposition
