import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 44b:2-3. Rav’s referral to Rabbah bar bar Hana is reconciled with the rule against reversing another authority’s prohibition.
MODEL: Consider only a favorable second ruling. Distinguish an unfavorable preliminary assessment a from its formal issuance i. The cited bar applies only to an issued prohibition. This does not determine the substantive ruling.
-/
namespace Talmud.UnissuedProhibition
open Catalog

def test (v w : Person) (a i : Prop) := v=«rav» ∧ w=«rabbah-bar-bar-chanah» ∧ ((i → a) ∧ ¬(a ∧ i))

theorem criterion (a : Prop) :
    test «rav» «rabbah-bar-bar-chanah» a False ∧ ¬test «rav» «rabbah-bar-bar-chanah» a True := by
  simp [test,«rav»,«rabbah-bar-bar-chanah»] at * <;> grind

theorem boundary (a i : Prop) (q : test «rav» «rabbah-bar-bar-chanah» a i) :
    test «rav» «rabbah-bar-bar-chanah» (¬a) i ∧ ¬i := by
  simp [test,«rav»,«rabbah-bar-bar-chanah»] at * <;> grind

end Talmud.UnissuedProhibition
