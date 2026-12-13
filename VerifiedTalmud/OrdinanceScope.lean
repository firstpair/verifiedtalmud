import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 96a:6-7. Rabbi Yose the Galilean reads days as excluding nights and special days. Rabbi Akiva confines this ordinance to Passover.
MODEL: Track exclusions of tefillin by this verse alone.
-/
namespace Talmud.OrdinanceScope
open Catalog

def test (v : Person) (night sabbath festival : Prop) := v=«rabbi-yose-hagelili» ∧ (night ∨ sabbath ∨ festival)

theorem unaffected (n s f : Prop) :
    (¬test «rabbi-yose-hagelili» n s f ∧ ¬test «rabbi-akiva» n s f) ↔ ¬n ∧ ¬s ∧ ¬f := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem sunrise (s f : Prop) :
    (test «rabbi-yose-hagelili» True s f ∧ ¬test «rabbi-yose-hagelili» False s f) ↔ ¬s ∧ ¬f := by
  simp [test]

end Talmud.OrdinanceScope
