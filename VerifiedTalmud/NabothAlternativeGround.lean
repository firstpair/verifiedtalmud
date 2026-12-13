import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 149b:6-7. Rabbi Yohanan identifies the spirit as Naboth’s but a falsehood explanation challenges the proposed proof.
MODEL: Fit exclusion to either a causal punishment rule or a lying rule, taking the exit as exclusion per Rav. Both acts are present in the proposed example. The rule selector is hypothetical.
-/
namespace Talmud.NabothAlternativeGround
open Catalog

def test (v w : Person) (r p l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«navot» ∧ ((r ∧ p) ∨ (¬r ∧ l))

theorem criterion (p l : Prop) :
    test «rabbi-yochanan-b-napacha» «navot» True p l ∧ test «rabbi-yochanan-b-napacha» «navot» False p l ↔ p ∧ l := by
  simp [test,«rabbi-yochanan-b-napacha»,«navot»] at * <;> grind

theorem boundary (r p l : Prop) (q : test «rabbi-yochanan-b-napacha» «navot» r p l) :
    (¬test «rabbi-yochanan-b-napacha» «navot» (¬r) p l ↔ ¬(p ∧ l)) := by
  simp [test,«rabbi-yochanan-b-napacha»,«navot»] at * <;> grind

end Talmud.NabothAlternativeGround
