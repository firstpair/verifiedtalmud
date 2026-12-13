import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 28b:12. Shimon compares two disqualifications by distinct stringencies in 28b:11–13.
MODEL: Compare the two features in the argument using a componentwise order. No rule about other features.
-/
namespace Talmud.CrossedStringencies
open Catalog

inductive Case where | first | goring
open Case

def features (v : Person) (c : Case) (u r : Prop) :=
  v = «shimon-bar-yochai» ∧ (u ↔ c=first) ∧ (r ↔ c=goring)

def includes (v : Person) (a b : Case) :=
  ∀ u r x y, features v a u r → features v b x y → (u → x) ∧ (r → y)

theorem neither :
    ¬ includes «shimon-bar-yochai» first goring ∧
    ¬ includes «shimon-bar-yochai» goring first := by
  constructor
  · intro h
    exact (h True False False True (by simp [features]) (by simp [features])).1 trivial
  · intro h
    exact (h False True True False (by simp [features]) (by simp [features])).2 trivial

theorem criterion (a b : Case) : includes «shimon-bar-yochai» a b ↔ a=b := by
  constructor
  · intro h; cases a <;> cases b <;> first | rfl | exact False.elim (neither.1 h) | exact False.elim (neither.2 h)
  · rintro rfl u r x y hu hx
    simp [features] at *
    grind

end Talmud.CrossedStringencies
