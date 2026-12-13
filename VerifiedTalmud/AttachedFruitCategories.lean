import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:6:4. Rabbi Yose son of Rabbi Bun reports Samuel on fruit shriveled while attached, susceptible as food yet subject to harvesting law.
MODEL: Contrast two tests for attachment. Let a be physical attachment, f food susceptibility and h harvest liability in the reported case. Variable d imposes a proposed requirement of detachment for susceptibility. Assume harvesting presupposes attachment. No inference about tithes.
-/
namespace Talmud.AttachedFruitCategories
open Catalog

def test (v w : Person) (a f h d : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«shmuel-(amora)» ∧ ((h → a) ∧ (d ∧ f → ¬a))

theorem criterion (a d : Prop) :
    test «rebbi-yose-b-rebbu-abun» «shmuel-(amora)» a True True d ↔ a ∧ ¬d := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a f h d : Prop) (q : test «rebbi-yose-b-rebbu-abun» «shmuel-(amora)» a f h d) (k : d) :
    (f → ¬h) ∧ (a → ¬f) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«shmuel-(amora)»] at * <;> grind

end Talmud.AttachedFruitCategories
