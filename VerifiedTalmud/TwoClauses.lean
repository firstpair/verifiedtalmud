import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 2a:8-10. Rabbi Yoḥanan distributes the clauses between the heifer and Yom Kippur. The Gemara uses a verbal analogy to exclude a single referent.
MODEL: Restrict to assignments of the two clauses to these two rites. A true flag denotes the heifer.
-/
namespace Talmud.TwoClauses
open Catalog

def test (v : Person) (perform atone analogy : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬atone ∧ (analogy → perform)

theorem unique (p a : Prop) :
    test «rabbi-yochanan-b-napacha» p a True ↔ p ∧ ¬a := by
  simp [test] at * <;> grind

theorem alternative (x : Prop) :
    test «rabbi-yochanan-b-napacha» False False x ∧ ¬test «rabbi-yochanan-b-napacha» True True x ↔ ¬x := by
  simp [test] at * <;> grind

end Talmud.TwoClauses
