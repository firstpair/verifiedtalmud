import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:1:6. Jonah and Ulla bar Ishmael transmit Eleazar's adding more than a litra. Compare the camel-wool majority rule in 9:1:1.
MODEL: A conditional arithmetic reading with one litra of competing wool. Leave later distinctions about a finished garment open.
-/
namespace Talmud.CamelMargin
open Catalog

def exceeds (report : Person) (unit camel : Nat) :=
  (report = «rabbi-yonah» ∨ report = «ulla-bar-yishmael») ∧ unit < camel

theorem least (u c k : Nat) :
    exceeds «ulla-bar-yishmael» u (c+k) ↔ u+1-c ≤ k := by
  simp [exceeds]; omega

theorem pool (u c v d : Nat) (h : exceeds «rabbi-yonah» u c)
    (q : v = d) : exceeds «ulla-bar-yishmael» (u+v) (c+d) := by
  simp [exceeds] at *; omega

theorem strict (u c : Nat) :
    exceeds «rabbi-yonah» u c ↔ c+u < 2*c := by
  simp [exceeds]; omega

end Talmud.CamelMargin
