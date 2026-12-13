import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:7:3. Rabbi Yudan reads the foreign vineyard case as buying without seeing the harvest.
MODEL: Compare the literal condition against personal harvesting with Rabbi Yudan’s proposed no-observation condition. Assume harvesting in person entails seeing it.
-/
namespace Talmud.HarvestKnowledgeRevision
open Catalog

def test (v : Person) (h s r : Prop) := v=«rabbi-yudan» ∧ ((h → s) ∧ (r → ¬s) ∧ (¬r → ¬h))

theorem criterion (h s : Prop) :
    test «rabbi-yudan» h s False ∧ ¬test «rabbi-yudan» h s True ↔ ¬h ∧ s := by
  simp [test] at * <;> grind

theorem boundary (h s : Prop) (q : test «rabbi-yudan» h s True) :
    test «rabbi-yudan» h s False ∧ ¬test «rabbi-yudan» h True True := by
  simp [test] at * <;> grind

end Talmud.HarvestKnowledgeRevision
