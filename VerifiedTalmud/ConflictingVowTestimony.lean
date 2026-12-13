import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:5:3. Rav locates the dispute in overall counts while Rabbi Yohanan locates it in enumeration.
MODEL: With two and five as the conflicting reports compare only no obligation versus the shared two. Let e mark enumeration. Read consensus as fixing the reported answer and dispute as admitting either.
-/
namespace Talmud.ConflictingVowTestimony
open Catalog

def test (v : Person) (e : Prop) (x : Nat) := (x=0 ∨ x=2) ∧ ((v=«rav» ∧ (e → x=2)) ∨ (v=«rabbi-yochanan-b-napacha» ∧ (¬e → x=0)))

theorem criterion (e : Prop) (x : Nat) :
    test «rav» e x ∧ test «rabbi-yochanan-b-napacha» e x ↔ (e ∧ x=2) ∨ (¬e ∧ x=0) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (e : Prop) :
    (test «rav» e 0 ∧ test «rav» e 2 ↔ test «rabbi-yochanan-b-napacha» (¬e) 0 ∧ test «rabbi-yochanan-b-napacha» (¬e) 2) ∧ ¬(test «rav» e 0 ∧ test «rabbi-yochanan-b-napacha» e 2) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ConflictingVowTestimony
