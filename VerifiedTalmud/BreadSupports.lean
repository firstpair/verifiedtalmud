import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 94b:6. Rabbi Abba bar Mamal links the boat description with table supports and the open-box description with floor supports.
MODEL: Treat these as the two alternatives in the discussion only.
-/
namespace Talmud.BreadSupports
open Catalog

def test (v : Person) (boat table : Prop) := v=«rebbi-abba-b-rebbi-mamal» ∧ (boat ↔ table)

theorem unique (b t u : Prop) (h : test «rebbi-abba-b-rebbi-mamal» b t) (k : test «rebbi-abba-b-rebbi-mamal» b u) :
    t ↔ u := by
  simp [test] at * <;> grind

theorem switch (b t : Prop) (h : test «rebbi-abba-b-rebbi-mamal» b t) :
    test «rebbi-abba-b-rebbi-mamal» (¬b) (¬t) ∧ ¬test «rebbi-abba-b-rebbi-mamal» (¬b) t := by
  simp [test] at * <;> grind

end Talmud.BreadSupports
