import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107a:6. Samuel identifies Rabbi Yohanan ben Nuri, while Rav allows the Rabbis as well by distinguishing impurity from Sabbath law.
MODEL: Compare Samuel’s identification read exclusively with Rav’s broader proposal. For the Rabbis let i mark disagreement over impurity and s mark Sabbath agreement. The switch e imports the former dispute into Sabbath classification as a hypothesis.
-/
namespace Talmud.SkinDomainDistinction
open Catalog

def test (v w : Person) (i s e : Prop) := v=«shmuel-(amora)» ∧ w=«rav» ∧ (s ∧ (e → ¬i))

theorem criterion (i s : Prop) :
    test «shmuel-(amora)» «rav» i s False ∧ ¬test «shmuel-(amora)» «rav» i s True ↔ i ∧ s := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (i e : Prop) (q : test «shmuel-(amora)» «rav» i True e) (h : i) :
    ¬e ∧ test «shmuel-(amora)» «rav» False True e := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

end Talmud.SkinDomainDistinction
