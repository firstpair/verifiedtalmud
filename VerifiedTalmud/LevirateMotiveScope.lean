import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 109a:18. Bar Kappara’s preference draws on Abba Shaul’s warning about ulterior motives.
MODEL: Model the three stated concerns as alternative grounds for the warning. Treat it as caution, without deriving a categorical lineage ruling.
-/
namespace Talmud.LevirateMotiveScope
open Catalog

def test (v w : Person) (a b c : Prop) := v=«bar-kappara» ∧ w=«abba-shaul» ∧ (a ∨ b ∨ c)

theorem criterion (a b c : Prop) :
    test «bar-kappara» «abba-shaul» a b c ∧ ¬test «bar-kappara» «abba-shaul» False b c ↔ a ∧ ¬b ∧ ¬c := by
  simp [test,«bar-kappara»,«abba-shaul»] at * <;> grind

theorem boundary (a b c : Prop) :
    test «bar-kappara» «abba-shaul» False b c ∧ test «bar-kappara» «abba-shaul» a False c ∧ test «bar-kappara» «abba-shaul» a b False ↔ (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by
  simp [test,«bar-kappara»,«abba-shaul»] at * <;> grind

end Talmud.LevirateMotiveScope
